"""Command-line interface for the Axiom v0.3 prototype."""

from __future__ import annotations

import argparse
import json
import os
import sys
from pathlib import Path

from .governance import GovernanceError, generate_ed25519_keypair, load_key_registry, registry_canonical_hash, revoke_key
from .parser import ParseError, parse_impl, parse_spec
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
from .vir import TypeCheckError, check_spec_file, lower_to_vir


def cmd_keygen(args: argparse.Namespace) -> int:
    try:
        _, pub_hex = generate_ed25519_keypair(
            args.id,
            Path(args.out_key),
            registry_path=Path(args.keys) if args.keys else None,
            role=args.role,
            min_approvals=args.min_approvals,
            project_id=args.project_id,
            policy_version=args.policy_version,
        )
    except GovernanceError as exc:
        print(f"[KEYGEN ERROR] {exc}")
        return 1
    print(f"[KEYGEN] key_id={args.id} public_key={pub_hex}")
    print(f"[KEYGEN] wrote private seed -> {args.out_key} (keep secret; do not commit)")
    if args.keys:
        reg_h = registry_canonical_hash(load_key_registry(Path(args.keys)))
        print(
            f"[KEYGEN] registered public key -> {args.keys} "
            f"(project={args.project_id}, policy_v={args.policy_version}, "
            f"min_approvals={args.min_approvals}, registry_hash={reg_h})"
        )
    return 0


def cmd_revoke_key(args: argparse.Namespace) -> int:
    try:
        revoke_key(
            Path(args.keys),
            key_id=args.id,
            bump_policy_version=args.bump_policy,
        )
        reg = load_key_registry(Path(args.keys))
        reg_h = registry_canonical_hash(reg)
    except GovernanceError as exc:
        print(f"[REVOKE ERROR] {exc}")
        return 1
    print(
        f"[REVOKED] key_id={args.id} in {args.keys} "
        f"(policy_version={reg.policy_version}, registry_hash={reg_h})"
    )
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
    proj_id = args.project_id
    pol_ver = args.policy_version
    reg_hash = ""
    if args.keys:
        try:
            reg = load_key_registry(Path(args.keys))
            proj_id = reg.project_id
            pol_ver = reg.policy_version
            reg_hash = registry_canonical_hash(reg)
        except GovernanceError as exc:
            print(f"[GOVERNANCE-BLOCKED] {exc}")
            return 1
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
            project_id=proj_id,
            policy_version=pol_ver,
            registry_hash=reg_hash,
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

    # Pre-verification SIS gate: approval (+ Ed25519 signatures & pinned registry hash if --keys) & consistency
    expected_reg = args.expected_registry_hash or os.environ.get("AXIOM_EXPECTED_REGISTRY_HASH", "")
    authenticated = False
    if args.lock or args.keys or expected_reg:
        if not args.lock:
            print("[SIS-BLOCKED] --keys or --expected-registry-hash requires --lock FILE.")
            return 1
        approval = check_spec_approval(
            spec_file,
            Path(args.lock),
            keys_path=Path(args.keys) if args.keys else None,
            expected_registry_hash=expected_reg,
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
    expected_reg = args.expected_registry_hash or os.environ.get("AXIOM_EXPECTED_REGISTRY_HASH", "")
    res = validate_proof_artifact(
        spec_file,
        impl_file,
        Path(args.lock),
        Path(args.proof),
        keys_path=Path(args.keys) if args.keys else None,
        require_proof_checked=args.require_proof_checked,
        expected_registry_hash=expected_reg,
    )
    if res.valid:
        mode = "ProofChecked" if res.proof_checked else "SolverVerified"
        auth = "Ed25519-authenticated" if res.authenticated_approval else "unsigned-dev"
        print(f"[VALID] Proof artifact is up to date (status={mode}, governance={auth}).")
        return 0
    for err in res.errors:
        print(f"[INVALID] {err}")
    return 1


def cmd_stage(args: argparse.Namespace) -> int:
    stage = str(args.stage_name)
    out: dict[str, object]
    try:
        if stage == "parse-spec":
            parse_spec(Path(args.file1).read_text(encoding="utf-8"))
            out = {"stage": stage, "accepted": True, "status": "Parsed", "error_kind": "", "detail": ""}
        elif stage == "parse-impl":
            parse_impl(Path(args.file1).read_text(encoding="utf-8"))
            out = {"stage": stage, "accepted": True, "status": "Parsed", "error_kind": "", "detail": ""}
        elif stage in ("check-vir", "verify"):
            if not args.file2:
                out = {
                    "stage": stage,
                    "accepted": False,
                    "status": "",
                    "error_kind": "IoError",
                    "detail": f"stage '{stage}' requires SPEC.ax IMPL.ax",
                }
            else:
                sf = parse_spec(Path(args.file1).read_text(encoding="utf-8"))
                im = parse_impl(Path(args.file2).read_text(encoding="utf-8"))
                all_specs = check_spec_file(sf)
                vir_fns = lower_to_vir(sf, im)
                if stage == "check-vir":
                    out = {"stage": stage, "accepted": True, "status": "Lowered", "error_kind": "", "detail": ""}
                else:
                    overall = VerifyStatus.VERIFIED
                    for fn_ir in vir_fns:
                        vr = verify_function(fn_ir, all_specs)
                        if vr.status == VerifyStatus.REFUTED:
                            overall = VerifyStatus.REFUTED
                            break
                        if vr.status == VerifyStatus.UNKNOWN:
                            overall = VerifyStatus.UNKNOWN
                    out = {
                        "stage": stage,
                        "accepted": overall == VerifyStatus.VERIFIED,
                        "status": overall.value,
                        "error_kind": "",
                        "detail": "",
                    }
        else:
            out = {
                "stage": stage,
                "accepted": False,
                "status": "",
                "error_kind": "UsageError",
                "detail": f"unknown stage '{stage}'",
            }
    except ParseError as exc:
        out = {"stage": stage, "accepted": False, "status": "", "error_kind": "ParseError", "detail": str(exc)}
    except TypeCheckError as exc:
        out = {"stage": stage, "accepted": False, "status": "", "error_kind": "TypeCheckError", "detail": str(exc)}
    except OSError as exc:
        out = {"stage": stage, "accepted": False, "status": "", "error_kind": "IoError", "detail": str(exc)}
    print(json.dumps(out))
    return 0 if out["accepted"] else 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="axiom", description="Axiom v0.3 Verifier & SIS CLI")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_key = sub.add_parser("keygen", help="Generate an Ed25519 approval keypair and register public key")
    p_key.add_argument("--id", required=True, help="Unique reviewer/key identifier (e.g. alice)")
    p_key.add_argument("--out-key", required=True, help="Output path for secret Ed25519 seed")
    p_key.add_argument("--keys", default=None, help="Trusted public-key registry (.sis.keys.json)")
    p_key.add_argument("--role", default="spec-owner")
    p_key.add_argument("--min-approvals", type=int, default=1)
    p_key.add_argument("--project-id", default="default", help="Project/repo identity bound into signatures")
    p_key.add_argument("--policy-version", type=int, default=1)
    p_key.set_defaults(func=cmd_keygen)

    p_rev = sub.add_parser("revoke-key", help="Revoke a reviewer key in .sis.keys.json")
    p_rev.add_argument("--id", required=True, help="Key ID to revoke")
    p_rev.add_argument("--keys", required=True, help="Trusted public-key registry (.sis.keys.json)")
    p_rev.add_argument("--bump-policy", action="store_true", help="Also increment policy_version")
    p_rev.set_defaults(func=cmd_revoke_key)

    p_app = sub.add_parser("approve", help="Approve (and optionally Ed25519-sign) a .spec.ax file")
    p_app.add_argument("spec")
    p_app.add_argument("--lock", required=True)
    p_app.add_argument("--approver", default="spec-owner")
    p_app.add_argument("--key", default=None, help="Ed25519 private seed file to sign the lockfile")
    p_app.add_argument("--key-id", default=None, help="Key ID matching .sis.keys.json (defaults to --approver)")
    p_app.add_argument("--keys", default=None, help="Optional .sis.keys.json to bind project_id/policy_version/registry_hash")
    p_app.add_argument("--project-id", default="default")
    p_app.add_argument("--policy-version", type=int, default=1)
    p_app.add_argument("--prev-spec", default=None, help="Previous .spec.ax for transactional refinement check")
    p_app.add_argument("--allow-breaking", action="store_true", help="Explicitly sign a breaking spec change")
    p_app.add_argument("--co-sign", action="store_true", help="Append signature to existing .sis.lock for m-of-n")
    p_app.set_defaults(func=cmd_approve)

    p_ver = sub.add_parser("verify", help="Verify .impl.ax against approved .spec.ax")
    p_ver.add_argument("spec")
    p_ver.add_argument("impl")
    p_ver.add_argument("--lock", default=None)
    p_ver.add_argument("--keys", default=None, help="Trusted public-key registry (.sis.keys.json)")
    p_ver.add_argument(
        "--expected-registry-hash",
        default="",
        help="Externally pinned SHA-256 fingerprint of .sis.keys.json (or set AXIOM_EXPECTED_REGISTRY_HASH)",
    )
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
        "--expected-registry-hash",
        default="",
        help="Externally pinned SHA-256 fingerprint of .sis.keys.json (or set AXIOM_EXPECTED_REGISTRY_HASH)",
    )
    p_chk.add_argument(
        "--require-proof-checked",
        action="store_true",
        help="Reject SolverVerified manifests unless independently ProofChecked via Carcara",
    )
    p_chk.set_defaults(func=cmd_check_proof)

    p_stg = sub.add_parser("stage", help="Run a single compiler stage and emit structured JSON")
    p_stg.add_argument("stage_name", choices=["parse-spec", "parse-impl", "check-vir", "verify"])
    p_stg.add_argument("file1")
    p_stg.add_argument("file2", nargs="?", default=None)
    p_stg.set_defaults(func=cmd_stage)

    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    sys.exit(main())
