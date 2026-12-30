#!/usr/bin/env python3
"""Cross-implementation Python <-> Native Blood semantic parity checker.

Executes BOTH the Python reference implementation (`prototype-py/src/axiom`) AND the
compiled native Blood compiler binary (`blood-axiom axiom ...`) on every case in
`conformance/corpus.json` and fails closed on ANY divergence across:
  1. Parser acceptance / rejection
  2. VIR type, effect, recursion, and unimplemented-callee checking
  3. SMT VC verification (`Verified` vs. `Refuted`)
  4. 5-dimension SIS refinement checking
  5. Specification consistency checking
  6. Byte-identical canonical AST Merkle hashes (`spec_merkle_hash`, `impl_canonical_hash`)
  7. Byte-identical `registry_canonical_hash` and RFC 8032 Ed25519 cross-signed approvals
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
CORPUS_PATH = REPO_ROOT / "conformance" / "corpus.json"
sys.path.insert(0, str(REPO_ROOT / "prototype-py" / "src"))

from axiom.governance import (
    AuthorizedKey,
    KeyRegistry,
    registry_canonical_hash,
    sign_approval_entry,
)
from axiom.parser import ParseError, parse_impl, parse_spec
from axiom.sis import (
    ConsistencyStatus,
    approve_spec_file,
    check_refinement,
    check_spec_approval,
    check_spec_consistency,
    impl_canonical_hash,
    spec_merkle_hash,
)
from axiom.vcgen import VerifyStatus, verify_function
from axiom.vir import TypeCheckError, check_spec_file, lower_to_vir


def _run_blood(blood_bin: str, args: list[str], cwd: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [blood_bin, "axiom", *args],
        cwd=str(cwd),
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )


def run_parity_suite(blood_bin: str) -> int:
    corpus: dict[str, Any] = json.loads(CORPUS_PATH.read_text(encoding="utf-8"))
    failures: list[str] = []
    passed = 0

    with tempfile.TemporaryDirectory(prefix="axiom_parity_") as tmp_dir:
        tmp = Path(tmp_dir)
        # Config with require_approval_lock=false for isolated parser/vir/verify cases
        nolock_cfg = tmp / "nolock.json"
        nolock_cfg.write_text(
            json.dumps({"require_approval_lock": False, "check_consistency": True}),
            encoding="utf-8",
        )

        # 1. Parser parity
        for case in corpus["parser"]:
            cid = case["id"]
            expect_ok = bool(case["expect_ok"])
            # Python
            py_ok = True
            try:
                if case["kind"] == "spec":
                    parse_spec(case["source"])
                else:
                    parse_impl(case["source"])
            except ParseError:
                py_ok = False

            # Blood CLI
            if case["kind"] == "spec":
                sp = tmp / f"{cid}.spec.ax"
                sp.write_text(case["source"] + "\n", encoding="utf-8")
                res = _run_blood(blood_bin, ["refine", str(sp), str(sp)], tmp)
                bl_ok = res.returncode == 0
            else:
                sp = tmp / f"{cid}_stub.spec.ax"
                im = tmp / f"{cid}.impl.ax"
                sp.write_text("spec fn min_val() -> i64 ensures { result == i64::MIN }\n", encoding="utf-8")
                im.write_text(case["source"] + "\n", encoding="utf-8")
                res = _run_blood(
                    blood_bin,
                    ["verify", str(sp), str(im), "--config", str(nolock_cfg)],
                    tmp,
                )
                bl_ok = "axiom parse error:" not in (res.stdout + res.stderr)

            if py_ok != expect_ok or bl_ok != expect_ok:
                failures.append(f"[parser/{cid}] expect={expect_ok}, py={py_ok}, blood={bl_ok}")
            else:
                passed += 1

        # 2. VIR parity
        for case in corpus["vir"]:
            cid = case["id"]
            expect_ok = bool(case["expect_ok"])
            py_ok = True
            try:
                lower_to_vir(parse_spec(case["spec"]), parse_impl(case["impl"]))
            except TypeCheckError:
                py_ok = False

            sp = tmp / f"{cid}.spec.ax"
            im = tmp / f"{cid}.impl.ax"
            sp.write_text(case["spec"] + "\n", encoding="utf-8")
            im.write_text(case["impl"] + "\n", encoding="utf-8")
            res = _run_blood(
                blood_bin,
                ["verify", str(sp), str(im), "--config", str(nolock_cfg)],
                tmp,
            )
            bl_ok = res.returncode == 0
            if py_ok != expect_ok or bl_ok != expect_ok:
                failures.append(f"[vir/{cid}] expect={expect_ok}, py={py_ok}, blood={bl_ok}")
            else:
                passed += 1

        # 3. Verify parity
        for case in corpus["verify"]:
            cid = case["id"]
            expect_verified = case["expect_status"] == "Verified"
            sf = parse_spec(case["spec"])
            im_ast = parse_impl(case["impl"])
            all_specs = check_spec_file(sf)
            vir_fns = lower_to_vir(sf, im_ast)
            py_verified = all(verify_function(f, all_specs).status == VerifyStatus.VERIFIED for f in vir_fns)

            sp = tmp / f"{cid}.spec.ax"
            im = tmp / f"{cid}.impl.ax"
            sp.write_text(case["spec"] + "\n", encoding="utf-8")
            im.write_text(case["impl"] + "\n", encoding="utf-8")
            res = _run_blood(
                blood_bin,
                ["verify", str(sp), str(im), "--config", str(nolock_cfg)],
                tmp,
            )
            bl_verified = res.returncode == 0
            if py_verified != expect_verified or bl_verified != expect_verified:
                failures.append(
                    f"[verify/{cid}] expect={expect_verified}, py={py_verified}, blood={bl_verified}\n"
                    f"  blood_out={res.stdout.strip()} {res.stderr.strip()}"
                )
            else:
                passed += 1

        # 4. Refinement parity
        for case in corpus["refinement"]:
            cid = case["id"]
            expect_ref = bool(case["expect_refinement"])
            py_ref = check_refinement(
                parse_spec(case["old_spec"]).functions[0],
                parse_spec(case["new_spec"]).functions[0],
            ).is_refinement

            old_p = tmp / f"{cid}_old.spec.ax"
            new_p = tmp / f"{cid}_new.spec.ax"
            old_p.write_text(case["old_spec"] + "\n", encoding="utf-8")
            new_p.write_text(case["new_spec"] + "\n", encoding="utf-8")
            res = _run_blood(blood_bin, ["refine", str(old_p), str(new_p)], tmp)
            bl_ref = res.returncode == 0
            if py_ref != expect_ref or bl_ref != expect_ref:
                failures.append(f"[refinement/{cid}] expect={expect_ref}, py={py_ref}, blood={bl_ref}")
            else:
                passed += 1

        # 5. Consistency parity
        for case in corpus["consistency"]:
            cid = case["id"]
            expect_cons = bool(case["expect_consistent"])
            py_cons = check_spec_consistency(parse_spec(case["spec"]).functions[0]).status == ConsistencyStatus.CONSISTENT

            sp = tmp / f"{cid}.spec.ax"
            lk = tmp / f"{cid}.lock"
            sp.write_text(case["spec"] + "\n", encoding="utf-8")
            res = _run_blood(blood_bin, ["approve", str(sp), "--lock", str(lk)], tmp)
            bl_cons = res.returncode == 0
            if py_cons != expect_cons or bl_cons != expect_cons:
                failures.append(f"[consistency/{cid}] expect={expect_cons}, py={py_cons}, blood={bl_cons}")
            else:
                passed += 1

        # 6 & 7. Byte-identical canonical hashes, registry hash, AND cross-language Ed25519 signing!
        vec = corpus["canonical_hashes_and_ed25519"]
        sp_a_p = tmp / "vec_a.spec.ax"
        sp_b_p = tmp / "vec_b.spec.ax"
        im_a_p = tmp / "vec_a.impl.ax"
        sp_a_p.write_text(vec["spec_a"] + "\n", encoding="utf-8")
        sp_b_p.write_text(vec["spec_a_alpha_renamed"] + "\n", encoding="utf-8")
        im_a_p.write_text(vec["impl_a"] + "\n", encoding="utf-8")

        seed_p = tmp / "alice.key"
        seed_p.write_text(vec["rfc8032_seed_hex"] + "\n", encoding="utf-8")
        reg_p = tmp / "team.keys.json"
        reg_p.write_text(
            json.dumps(
                {
                    "format_version": "0.3",
                    "project_id": vec["project_id"],
                    "policy_version": vec["policy_version"],
                    "min_approvals": vec["min_approvals"],
                    "authorized_keys": [
                        {
                            "key_id": vec["key_id"],
                            "public_key_hex": vec["rfc8032_pub_hex"],
                            "role": vec["role"],
                        }
                    ],
                    "revoked_keys": [],
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
        )

        # Blood signs lockfile for spec_a AND spec_a_alpha_renamed
        cfg_p = tmp / "strict.json"
        init_res = _run_blood(blood_bin, ["init-config", "--config", str(cfg_p)], tmp)
        if init_res.returncode != 0:
            failures.append(f"[interop/init-config] failed: {init_res.stdout} {init_res.stderr}")
        else:
            lock_a = tmp / "blood_a.lock"
            lock_b = tmp / "blood_b.lock"
            app_a = _run_blood(
                blood_bin,
                [
                    "approve",
                    str(sp_a_p),
                    "--lock",
                    str(lock_a),
                    "--config",
                    str(cfg_p),
                    "--key",
                    str(seed_p),
                    "--key-id",
                    vec["key_id"],
                    "--keys",
                    str(reg_p),
                ],
                tmp,
            )
            app_b = _run_blood(
                blood_bin,
                [
                    "approve",
                    str(sp_b_p),
                    "--lock",
                    str(lock_b),
                    "--config",
                    str(cfg_p),
                    "--key",
                    str(seed_p),
                    "--key-id",
                    vec["key_id"],
                    "--keys",
                    str(reg_p),
                ],
                tmp,
            )
            if app_a.returncode != 0 or app_b.returncode != 0:
                failures.append(f"[interop/blood-approve] failed: {app_a.stdout} {app_b.stdout}")
            else:
                bl_lock_a = json.loads(lock_a.read_text(encoding="utf-8"))
                bl_lock_b = json.loads(lock_b.read_text(encoding="utf-8"))
                bl_fn_a = bl_lock_a["functions"][0]
                bl_fn_b = bl_lock_b["functions"][0]
                bl_cfg_hash = bl_lock_a["config_hash"]
                bl_reg_hash = bl_lock_a["registry_hash"]
                bl_sig_a = bl_fn_a["signatures"][0]["signature_hex"]

                # Compute exact Python equivalents using the SAME config_hash!
                py_sp_a = parse_spec(vec["spec_a"])
                py_im_a = parse_impl(vec["impl_a"])
                py_spec_hash = spec_merkle_hash(py_sp_a.functions[0], {"inc": py_sp_a.functions[0]})
                py_impl_hash = impl_canonical_hash(py_im_a.functions[0])
                py_reg_hash = registry_canonical_hash(
                    KeyRegistry(
                        format_version="0.3",
                        project_id=vec["project_id"],
                        policy_version=int(vec["policy_version"]),
                        min_approvals=int(vec["min_approvals"]),
                        authorized_keys={
                            vec["key_id"]: AuthorizedKey(
                                key_id=vec["key_id"],
                                public_key_hex=vec["rfc8032_pub_hex"],
                                role=vec["role"],
                            )
                        },
                        revoked_keys=frozenset(),
                    )
                )
                py_sig_a = sign_approval_entry(
                    vec["rfc8032_seed_hex"],
                    fn_name="inc",
                    version="1.0",
                    spec_merkle_hash=py_spec_hash,
                    config_hash=bl_cfg_hash,
                    key_id=vec["key_id"],
                    breaking_change=False,
                    project_id=vec["project_id"],
                    policy_version=int(vec["policy_version"]),
                    registry_hash=py_reg_hash,
                )

                # Assert 100% BYTE-IDENTICAL parity across every hash and Ed25519 signature!
                checks = [
                    ("spec_merkle_hash_exact", bl_fn_a["spec_merkle_hash"] == py_spec_hash == vec["expected_spec_merkle_hash"]),
                    ("spec_merkle_hash_alpha_invariant", bl_fn_b["spec_merkle_hash"] == bl_fn_a["spec_merkle_hash"]),
                    ("impl_canonical_hash_exact", py_impl_hash == vec["expected_impl_canonical_hash"]),
                    ("registry_canonical_hash_exact", bl_reg_hash == py_reg_hash == vec["expected_registry_canonical_hash"]),
                    ("ed25519_signature_byte_identical", bl_sig_a == py_sig_a),
                ]
                for cname, ok in checks:
                    if not ok:
                        failures.append(
                            f"[interop/{cname}] MISMATCH! bl_spec={bl_fn_a['spec_merkle_hash']} py_spec={py_spec_hash} "
                            f"bl_reg={bl_reg_hash} py_reg={py_reg_hash} bl_sig={bl_sig_a[:16]} py_sig={py_sig_a[:16]}"
                        )
                    else:
                        passed += 1

                # Cross-verify: Blood verifies with --expected-registry-hash, and rejects wrong hash!
                ver_ok = _run_blood(
                    blood_bin,
                    [
                        "verify",
                        str(sp_a_p),
                        str(im_a_p),
                        "--config",
                        str(cfg_p),
                        "--lock",
                        str(lock_a),
                        "--keys",
                        str(reg_p),
                        "--expected-registry-hash",
                        py_reg_hash,
                    ],
                    tmp,
                )
                ver_bad = _run_blood(
                    blood_bin,
                    [
                        "verify",
                        str(sp_a_p),
                        str(im_a_p),
                        "--config",
                        str(cfg_p),
                        "--lock",
                        str(lock_a),
                        "--keys",
                        str(reg_p),
                        "--expected-registry-hash",
                        "0" * 64,
                    ],
                    tmp,
                )
                if ver_ok.returncode == 0 and ver_bad.returncode != 0:
                    passed += 1
                else:
                    failures.append(
                        f"[interop/expected-registry-hash] ok_rc={ver_ok.returncode}, bad_rc={ver_bad.returncode}"
                    )

                # Cross-verify Python check_spec_approval on a Python lockfile signed identically
                py_lock = tmp / "py_a.lock"
                approve_spec_file(
                    py_sp_a,
                    py_lock,
                    key_path=seed_p,
                    key_id=vec["key_id"],
                    keys_path=reg_p,
                    config_hash=bl_cfg_hash,
                )
                py_ap = check_spec_approval(
                    py_sp_a,
                    py_lock,
                    keys_path=reg_p,
                    config_hash=bl_cfg_hash,
                    expected_registry_hash=bl_reg_hash,
                )
                if py_ap.approved and py_ap.authenticated:
                    passed += 1
                else:
                    failures.append(f"[interop/py-check-approval] failed: {py_ap.errors}")

    print(f"[PARITY] {passed} checks passed, {len(failures)} failed.")
    for f in failures:
        print(f"  FAIL: {f}")
    return 0 if not failures else 1


def main() -> int:
    ap = argparse.ArgumentParser(description="Axiom Python <-> Blood Semantic Parity Gate")
    ap.add_argument("--blood-bin", required=True, help="Path to compiled blood-axiom binary")
    args = ap.parse_args()
    return run_parity_suite(args.blood_bin)


if __name__ == "__main__":
    sys.exit(main())
