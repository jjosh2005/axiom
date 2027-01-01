#!/usr/bin/env python3
"""Cross-implementation Python <-> Native Blood structured-stage parity gate.

Executes BOTH the Python reference CLI (`python -m axiom stage ...`) AND the
compiled native Blood compiler binary (`blood-axiom axiom stage ...`) on every
case in `conformance/corpus.json` and compares structured JSON stage results
(zero CLI text-scraping heuristics!), plus cross-signed Ed25519 governance
interoperability and VIR-to-Blood translation validation.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
CORPUS_PATH = REPO_ROOT / "conformance" / "corpus.json"
sys.path.insert(0, str(REPO_ROOT / "prototype-py" / "src"))

from axiom.governance import (  # noqa: E402
    AuthorizedKey,
    KeyRegistry,
    registry_canonical_hash,
    sign_approval_entry,
)
from axiom.parser import parse_impl, parse_spec  # noqa: E402
from axiom.sis import (  # noqa: E402
    ConsistencyStatus,
    approve_spec_file,
    check_refinement,
    check_spec_approval,
    check_spec_consistency,
    impl_canonical_hash,
    spec_merkle_hash,
)
from axiom.vir import lower_to_vir  # noqa: E402
from axiom.vir_interp import eval_vir_function  # noqa: E402


def _run_blood(blood_bin: str, args: list[str], cwd: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(  # noqa: S603
        [blood_bin, "axiom", *args],
        cwd=str(cwd),
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )


def _run_py_stage(args: list[str], cwd: Path) -> dict[str, Any]:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(REPO_ROOT / "prototype-py" / "src")
    res = subprocess.run(  # noqa: S603
        [sys.executable, "-m", "axiom", "stage", *args],
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    line = res.stdout.strip().splitlines()[-1] if res.stdout.strip() else "{}"
    return dict(json.loads(line))


def _run_blood_stage(blood_bin: str, args: list[str], cwd: Path) -> dict[str, Any]:
    res = _run_blood(blood_bin, ["stage", *args], cwd)
    raw = res.stdout.strip() or res.stderr.strip()
    line = raw.splitlines()[-1] if raw else "{}"
    return dict(json.loads(line))


def run_parity_suite(blood_bin: str) -> int:
    corpus: dict[str, Any] = json.loads(CORPUS_PATH.read_text(encoding="utf-8"))
    failures: list[str] = []
    passed = 0

    with tempfile.TemporaryDirectory(prefix="axiom_parity_") as tmp_dir:
        tmp = Path(tmp_dir)

        # 1. Structured Parser Stage Parity (`parse-spec` / `parse-impl`)
        for case in corpus["parser"]:
            cid = case["id"]
            expect_ok = bool(case["expect_ok"])
            stage_name = "parse-spec" if case["kind"] == "spec" else "parse-impl"
            src_path = tmp / f"{cid}.ax"
            src_path.write_text(case["source"] + "\n", encoding="utf-8")

            py_out = _run_py_stage([stage_name, str(src_path)], tmp)
            bl_out = _run_blood_stage(blood_bin, [stage_name, str(src_path)], tmp)

            expected_err = "" if expect_ok else "ParseError"
            ok = (
                py_out.get("stage") == stage_name
                and bl_out.get("stage") == stage_name
                and py_out.get("accepted") is expect_ok
                and bl_out.get("accepted") is expect_ok
                and py_out.get("error_kind") == expected_err
                and bl_out.get("error_kind") == expected_err
            )
            if not ok:
                failures.append(f"[stage/{stage_name}/{cid}] expect={expect_ok} py={py_out} blood={bl_out}")
            else:
                passed += 1

        # 2. Structured VIR Stage Parity (`check-vir`)
        for case in corpus["vir"]:
            cid = case["id"]
            expect_ok = bool(case["expect_ok"])
            sp = tmp / f"{cid}.spec.ax"
            im = tmp / f"{cid}.impl.ax"
            sp.write_text(case["spec"] + "\n", encoding="utf-8")
            im.write_text(case["impl"] + "\n", encoding="utf-8")

            py_out = _run_py_stage(["check-vir", str(sp), str(im)], tmp)
            bl_out = _run_blood_stage(blood_bin, ["check-vir", str(sp), str(im)], tmp)
            expected_err = "" if expect_ok else "TypeCheckError"
            ok = (
                py_out.get("stage") == "check-vir"
                and bl_out.get("stage") == "check-vir"
                and py_out.get("accepted") is expect_ok
                and bl_out.get("accepted") is expect_ok
                and py_out.get("error_kind") == expected_err
                and bl_out.get("error_kind") == expected_err
            )
            if not ok:
                failures.append(f"[stage/check-vir/{cid}] expect={expect_ok} py={py_out} blood={bl_out}")
            else:
                passed += 1

        # 3. Structured Verification Stage Parity (`verify`)
        for case in corpus["verify"]:
            cid = case["id"]
            expect_status = str(case["expect_status"])
            expect_ok = expect_status == "Verified"
            sp = tmp / f"{cid}.spec.ax"
            im = tmp / f"{cid}.impl.ax"
            sp.write_text(case["spec"] + "\n", encoding="utf-8")
            im.write_text(case["impl"] + "\n", encoding="utf-8")

            py_out = _run_py_stage(["verify", str(sp), str(im)], tmp)
            bl_out = _run_blood_stage(blood_bin, ["verify", str(sp), str(im)], tmp)
            ok = (
                py_out.get("stage") == "verify"
                and bl_out.get("stage") == "verify"
                and py_out.get("accepted") is expect_ok
                and bl_out.get("accepted") is expect_ok
                and py_out.get("status") == expect_status
                and bl_out.get("status") == expect_status
            )
            if not ok:
                failures.append(f"[stage/verify/{cid}] expect={expect_status} py={py_out} blood={bl_out}")
            else:
                passed += 1

        # 4. Refinement Parity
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

        # 5. Consistency Parity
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

                checks = [
                    ("spec_merkle_hash_exact", bl_fn_a["spec_merkle_hash"] == py_spec_hash == vec["expected_spec_merkle_hash"]),
                    ("spec_merkle_hash_alpha_invariant", bl_fn_b["spec_merkle_hash"] == bl_fn_a["spec_merkle_hash"]),
                    ("impl_canonical_hash_exact", py_impl_hash == vec["expected_impl_canonical_hash"]),
                    ("registry_canonical_hash_exact", bl_reg_hash == py_reg_hash == vec["expected_registry_canonical_hash"]),
                    ("ed25519_signature_byte_identical", bl_sig_a == py_sig_a),
                ]
                for cname, ok in checks:
                    if not ok:
                        failures.append(f"[interop/{cname}] MISMATCH!")
                    else:
                        passed += 1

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
                    failures.append(f"[interop/expected-registry-hash] ok_rc={ver_ok.returncode}, bad_rc={ver_bad.returncode}")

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

        # 8. VIR-to-Native Translation Validation:
        # Compare independent Python Typed VIR interpreter against compiled Blood native binary!
        tv_spec_src = (
            "spec fn helper(__call_helper_1: i64) -> i64\n"
            "    requires { __call_helper_1 >= -100 && __call_helper_1 <= 100 }\n"
            "    ensures { result == (__call_helper_1 / 2) + (__call_helper_1 % 2) }\n"
            "spec fn main() -> i64\n"
            "    ensures { result == 27 }\n"
        )
        tv_impl_src = (
            "fn helper(__call_helper_1: i64) -> i64 {\n"
            "    let q = __call_helper_1 / 2;\n"
            "    let r = __call_helper_1 % 2;\n"
            "    return q + r;\n"
            "}\n"
            "fn main() -> i64 {\n"
            "    let a = helper(-7);\n"
            "    let a = if a < 0 { a + 31 } else { 0 };\n"
            "    return a;\n"
            "}\n"
        )
        tv_vir = lower_to_vir(parse_spec(tv_spec_src), parse_impl(tv_impl_src))
        tv_vir_map = {f.name: f for f in tv_vir}
        vir_expected = eval_vir_function(tv_vir_map["main"], [], tv_vir_map, enforce_callee_preconds=True)

        tv_sp = tmp / "tv.spec.ax"
        tv_im = tmp / "tv.impl.ax"
        tv_lk = tmp / "tv.lock"
        tv_exe = tmp / ("tv_app.exe" if os.name == "nt" else "tv_app")
        tv_sp.write_text(tv_spec_src, encoding="utf-8")
        tv_im.write_text(tv_impl_src, encoding="utf-8")
        app_tv = _run_blood(blood_bin, ["approve", str(tv_sp), "--lock", str(tv_lk), "--config", str(cfg_p)], tmp)
        bld_tv = _run_blood(
            blood_bin,
            ["build", str(tv_sp), str(tv_im), "--config", str(cfg_p), "--lock", str(tv_lk), "-o", str(tv_exe)],
            tmp,
        )
        if app_tv.returncode != 0 or bld_tv.returncode != 0 or not tv_exe.exists():
            failures.append(f"[translation-validation/build] failed: {bld_tv.stdout} {bld_tv.stderr}")
        else:
            run_tv = subprocess.run([str(tv_exe)], capture_output=True, text=True, timeout=30, check=False)  # noqa: S603
            if run_tv.returncode == 0 and run_tv.stdout.strip() == str(vir_expected):
                passed += 1
            else:
                failures.append(
                    f"[translation-validation/run] VIR={vir_expected}, native_stdout={run_tv.stdout.strip()!r}, rc={run_tv.returncode}"
                )

    print(f"[PARITY] {passed} checks passed, {len(failures)} failed.")
    for f in failures:
        print(f"  FAIL: {f}")
    return 0 if not failures else 1


def main() -> int:
    ap = argparse.ArgumentParser(description="Axiom Python <-> Blood Structured Semantic Parity Gate")
    ap.add_argument("--blood-bin", required=True, help="Path to compiled blood-axiom binary")
    args = ap.parse_args()
    return run_parity_suite(args.blood_bin)


if __name__ == "__main__":
    sys.exit(main())
