"""Command-line interface for the Axiom v0.2 prototype."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from .parser import parse_impl, parse_spec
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


def cmd_approve(args: argparse.Namespace) -> int:
    spec_file = parse_spec(Path(args.spec).read_text(encoding="utf-8"))
    check_spec_file(spec_file)
    for fn in spec_file.functions:
        cons = check_spec_consistency(fn)
        if cons.status != ConsistencyStatus.CONSISTENT:
            print(f"[REJECT] {fn.name}: consistency check failed ({cons.status.value}): {cons.reason}")
            return 1
    lock_data = approve_spec_file(spec_file, Path(args.lock), approver=args.approver)
    for name, entry in lock_data["functions"].items():
        print(f"[APPROVED] {name} v{entry['version']} hash={entry['spec_merkle_hash'][:16]}...")
    return 0


def cmd_verify(args: argparse.Namespace) -> int:
    spec_file = parse_spec(Path(args.spec).read_text(encoding="utf-8"))
    impl_file = parse_impl(Path(args.impl).read_text(encoding="utf-8"))

    # Pre-verification SIS gate: approval & consistency
    if args.lock:
        approval = check_spec_approval(spec_file, Path(args.lock))
        if not approval.approved:
            for err in approval.errors:
                print(f"[SIS-BLOCKED] {err}")
            return 1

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

    if args.proof:
        write_proof_artifact(spec_file, impl_file, results, Path(args.proof))
        print(f"Wrote proof artifact: {args.proof}")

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
            print(f"[REFINEMENT REJECTED] {name} ({res.status.value}):")
            for r in res.reasons:
                print(f"  - {r}")
            for k, ce in res.counterexamples.items():
                print(f"  - counterexample ({k}): {ce}")
    return 0 if ok else 1


def cmd_check_proof(args: argparse.Namespace) -> int:
    spec_file = parse_spec(Path(args.spec).read_text(encoding="utf-8"))
    impl_file = parse_impl(Path(args.impl).read_text(encoding="utf-8"))
    res = validate_proof_artifact(spec_file, impl_file, Path(args.lock), Path(args.proof))
    if res.valid:
        print("[VALID] Proof artifact is authentic, approved, and up to date.")
        return 0
    for err in res.errors:
        print(f"[INVALID] {err}")
    return 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="axiom", description="Axiom v0.2 Verifier & SIS CLI")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_app = sub.add_parser("approve", help="Approve a .spec.ax file and write .sis.lock")
    p_app.add_argument("spec")
    p_app.add_argument("--lock", required=True)
    p_app.add_argument("--approver", default="spec-owner")
    p_app.set_defaults(func=cmd_approve)

    p_ver = sub.add_parser("verify", help="Verify .impl.ax against approved .spec.ax")
    p_ver.add_argument("spec")
    p_ver.add_argument("impl")
    p_ver.add_argument("--lock", default=None)
    p_ver.add_argument("--proof", default=None)
    p_ver.set_defaults(func=cmd_verify)

    p_ref = sub.add_parser("refine", help="Check whether new .spec.ax refines old .spec.ax")
    p_ref.add_argument("old_spec")
    p_ref.add_argument("new_spec")
    p_ref.set_defaults(func=cmd_refine)

    p_chk = sub.add_parser("check-proof", help="Independently validate a .proof.json artifact")
    p_chk.add_argument("spec")
    p_chk.add_argument("impl")
    p_chk.add_argument("--lock", required=True)
    p_chk.add_argument("--proof", required=True)
    p_chk.set_defaults(func=cmd_check_proof)

    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    sys.exit(main())
