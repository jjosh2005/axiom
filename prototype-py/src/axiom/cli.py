"""Command-line interface for the Axiom v0.3 prototype."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from .governance import GovernanceError, generate_ed25519_keypair
from .parser import parse_impl, parse_spec
from .proof_checker import certify_verify_results
from .sis import (
    ConsistencyStatus,
    approve_spec_file,
    check_refinement,
    check_spec_approval,
    check_spec_consistency,
    validate_proof_artifact,
    write_proof_artifact,
)
from .vcgen import VerifyStatus, verify_function
from .vir import check_spec_file, lower_to_vir


def cmd_keygen(args: argparse.Namespace) -> int:
    try:
        _, pub_hex = generate_ed25519_keypair(
            args.id,
            Path(args.out_key),
            registry_path=Path(args.keys) if args.keys else None,
            role=args.role,
            min_approvals=args.min_approvals,
        )
    except GovernanceError as exc:
        print(f"[KEYGEN ERROR] {exc}")
        return 1
    print(f"[KEYGEN] key_id={args.id} public_key={pub_hex}")
    print(f"[KEYGEN] wrote private seed -> {args.out_key} (keep secret; do not commit)")
    if args.keys:
        print(f"[KEYGEN] registered public key -> {args.keys} (min_approvals={args.min_approvals})")
    return 0


def cmd_approve(args: argparse.Namespace) -> int:
    spec_file = parse_spec(Path(args.spec).read_text(encoding="utf-8"))
    check_spec_file(spec_file)
    for fn in spec_file.functions:
        cons = check_spec_consistency(fn)
        if cons.status != ConsistencyStatus.CONSISTENT:
            print(f"[REJECT] {fn.name}: consistency check failed ({cons.status.value}): {cons.reason}")
            return 1

    prev_spec = (
        parse_spec(Path(args.prev_spec).read_text(encoding="utf-8")) if args.prev_spec else None
    )
    try:
        lock_data = approve_spec_file(
            spec_file,
            Path(args.lock),
            approver=args.approver,
            key_path=Path(args.key) if args.key else None,
            key_id=args.key_id or args.approver,
            prev_spec=prev_spec,
            allow_breaking=args.allow_breaking,
            co_sign=args.co_sign,
        )
    except GovernanceError as exc:
        print(f"[GOVERNANCE-BLOCKED] {exc}")
        return 1

    signed_tag = "Ed25519-SIGNED" if args.key else "UNSIGNED-DEV"
    for name, entry in lock_data["functions"].items():
        sigs = len(entry.get("signatures", []))
        print(
            f"[APPROVED:{signed_tag}] {name} v{entry['version']} "
            f"hash={entry['spec_merkle_hash'][:16]}... sigs={sigs}"
        )
    return 0


def cmd_verify(args: argparse.Namespace) -> int:
    spec_file = parse_spec(Path(args.spec).read_text(encoding="utf-8"))
    impl_file = parse_impl(Path(args.impl).read_text(encoding="utf-8"))

    # Pre-verification SIS gate: approval (+ Ed25519 signatures if --keys) & consistency
    authenticated = False
    if args.lock:
        approval = check_spec_approval(
            spec_file,
            Path(args.lock),
            keys_path=Path(args.keys) if args.keys else None,
        )
        if not approval.approved:
            for err in approval.errors:
                print(f"[SIS-BLOCKED] {err}")
            return 1
        authenticated = approval.authenticated

    all_specs = check_spec_file(spec_file)
    for fn in spec_file.functions:
        cons = check_spec_consistency(fn)
        if cons.status != ConsistencyStatus.CONSISTENT:
            print(f"[SIS-CONSISTENCY] {fn.name}: {cons.status.value} — {cons.reason}")
            return 1

    vir_fns = lower_to_vir(spec_file, impl_file)
    results = []
    ok = True
    for fn_ir in vir_fns:
        res = verify_function(fn_ir, all_specs)
        results.append(res)
        print(f"[{res.status.value.upper()}] {res.name} ({len(res.obligations)} obligations)")
        for ob in res.obligations:
            if ob.status != VerifyStatus.VERIFIED:
                ok = False
                ce = f" counterexample={ob.counterexample}" if ob.counterexample else ""
                print(f"  - {ob.label}: {ob.status.value} ({ob.reason}){ce}")

    cert = None
    if ok and args.certify:
        cert = certify_verify_results(results, carcara_bin=args.carcara)
        if cert.proof_checked:
            print(
                f"[PROOF-CHECKED] {len(cert.obligations)} Alethe certificate(s) verified by {cert.checker_version}"
            )
        else:
            ok = False
            for err in cert.errors:
                print(f"[PROOF-CHECK FAILED] {err}")

    if args.proof:
        manifest = write_proof_artifact(
            spec_file,
            impl_file,
            results,
            Path(args.proof),
            certification=cert,
            authenticated_approval=authenticated,
        )
        print(
            f"Wrote proof artifact: {args.proof} "
            f"(status={manifest['overall_status']}, authenticated={authenticated})"
        )

    return 0 if ok else 1


def cmd_refine(args: argparse.Namespace) -> int:
    old_spec_file = parse_spec(Path(args.old_spec).read_text(encoding="utf-8"))
    new_spec_file = parse_spec(Path(args.new_spec).read_text(encoding="utf-8"))
    old_specs = check_spec_file(old_spec_file)
    new_specs = check_spec_file(new_spec_file)

    ok = True
    for name, old_fn in old_specs.items():
        if name not in new_specs:
            print(f"[REJECT] {name}: missing from proposed specification.")
            ok = False
            continue
        res = check_refinement(old_fn, new_specs[name])
        if res.is_refinement:
            print(f"[REFINEMENT OK] {name}")
        else:
            ok = False
            print(
                f"[REFINEMENT REJECTED] {name} ({res.status.value}; "
                f"sig={res.signature_status.value}, pre={res.precondition_status.value}, "
                f"post={res.postcondition_status.value}, eff={res.effects_status.value}, "
                f"frame={res.frame_status.value}):"
            )
            for r in res.reasons:
                print(f"  - {r}")
            for k, ce in res.counterexamples.items():
                print(f"  - counterexample ({k}): {ce}")
    return 0 if ok else 1


def cmd_check_proof(args: argparse.Namespace) -> int:
    spec_file = parse_spec(Path(args.spec).read_text(encoding="utf-8"))
    impl_file = parse_impl(Path(args.impl).read_text(encoding="utf-8"))
    res = validate_proof_artifact(
        spec_file,
        impl_file,
        Path(args.lock),
        Path(args.proof),
        keys_path=Path(args.keys) if args.keys else None,
        require_proof_checked=args.require_proof_checked,
    )
    if res.valid:
        mode = "ProofChecked" if res.proof_checked else "SolverVerified"
        auth = "Ed25519-authenticated" if res.authenticated_approval else "unsigned-dev"
        print(f"[VALID] Proof artifact is up to date (status={mode}, governance={auth}).")
        return 0
    for err in res.errors:
        print(f"[INVALID] {err}")
    return 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="axiom", description="Axiom v0.3 Verifier & SIS CLI")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_key = sub.add_parser("keygen", help="Generate an Ed25519 approval keypair and register public key")
    p_key.add_argument("--id", required=True, help="Unique reviewer/key identifier (e.g. alice)")
    p_key.add_argument("--out-key", required=True, help="Output path for secret Ed25519 seed")
    p_key.add_argument("--keys", default=None, help="Trusted public-key registry (.sis.keys.json)")
    p_key.add_argument("--role", default="spec-owner")
    p_key.add_argument("--min-approvals", type=int, default=1)
    p_key.set_defaults(func=cmd_keygen)

    p_app = sub.add_parser("approve", help="Approve (and optionally Ed25519-sign) a .spec.ax file")
    p_app.add_argument("spec")
    p_app.add_argument("--lock", required=True)
    p_app.add_argument("--approver", default="spec-owner")
    p_app.add_argument("--key", default=None, help="Ed25519 private seed file to sign the lockfile")
    p_app.add_argument("--key-id", default=None, help="Key ID matching .sis.keys.json (defaults to --approver)")
    p_app.add_argument("--prev-spec", default=None, help="Previous .spec.ax for transactional refinement check")
    p_app.add_argument("--allow-breaking", action="store_true", help="Explicitly sign a breaking spec change")
    p_app.add_argument("--co-sign", action="store_true", help="Append signature to existing .sis.lock for m-of-n")
    p_app.set_defaults(func=cmd_approve)

    p_ver = sub.add_parser("verify", help="Verify .impl.ax against approved .spec.ax")
    p_ver.add_argument("spec")
    p_ver.add_argument("impl")
    p_ver.add_argument("--lock", default=None)
    p_ver.add_argument("--keys", default=None, help="Trusted public-key registry (.sis.keys.json)")
    p_ver.add_argument("--proof", default=None)
    p_ver.add_argument("--certify", action="store_true", help="Generate cvc5 Alethe proofs and check via Carcara")
    p_ver.add_argument("--carcara", default=None, help="Explicit path to Carcara proof checker binary")
    p_ver.set_defaults(func=cmd_verify)

    p_ref = sub.add_parser("refine", help="Check whether new .spec.ax refines old .spec.ax")
    p_ref.add_argument("old_spec")
    p_ref.add_argument("new_spec")
    p_ref.set_defaults(func=cmd_refine)

    p_chk = sub.add_parser("check-proof", help="Validate a .proof.json artifact and Ed25519 governance")
    p_chk.add_argument("spec")
    p_chk.add_argument("impl")
    p_chk.add_argument("--lock", required=True)
    p_chk.add_argument("--proof", required=True)
    p_chk.add_argument("--keys", default=None, help="Trusted public-key registry (.sis.keys.json)")
    p_chk.add_argument(
        "--require-proof-checked",
        action="store_true",
        help="Reject SolverVerified manifests unless independently ProofChecked via Carcara",
    )
    p_chk.set_defaults(func=cmd_check_proof)

    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    sys.exit(main())
