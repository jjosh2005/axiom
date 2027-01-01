#!/usr/bin/env python3
"""Systematic Multi-Program VIR-to-Native Translation Validation Suite.

Compares independent execution of Typed VIR (`vir_interp.py`) against compiled
native executables emitted by `blood-axiom axiom build` across:
  1. Curated boundary & feature programs covering all 21 `VirExpr` and 4 `VirStmt`
     constructors, `i64` extrema (`I64_MIN`/`I64_MAX`), truncating `/` and `%` on
     negative operands, short-circuit `&&`/`||`/`=>`, branch-scoped shadowing,
     empty `else` fallthrough, nested calls, collision names, and both `i64` and
     `bool` entry returns.
  2. Deterministically seeded grammar-generated programs exercising arbitrary nested
     arithmetic, comparisons, boolean logic, conditionals, shadowing, and calls.
  3. Runtime trap agreement: verifies that concrete trapping programs (`1 / 0`,
     `I64_MIN / -1`, `I64_MIN % -1`, `I64_MAX + 1`, `-I64_MIN`) trap in `vir_interp`,
     are refused fail-closed by `blood-axiom axiom build`, AND (when the underlying
     Blood compiler is supplied) trap with non-zero exit status in guarded native
     execution rather than silently wrapping.

Note: Systematic differential translation validation provides strong empirical
evidence of VIR -> Blood -> Native semantic agreement; it is NOT a formal proof
of LLVM backend correctness.
"""

from __future__ import annotations

import argparse
import os
import random
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "prototype-py" / "src"))

from axiom.parser import parse_impl, parse_spec  # noqa: E402
from axiom.vir import lower_to_vir  # noqa: E402
from axiom.vir_interp import VirRuntimeTrap, eval_vir_function  # noqa: E402


@dataclass(frozen=True)
class ProgramCase:
    case_id: str
    spec_src: str
    impl_src: str
    entry_fn: str = "main"


def _curated_cases() -> list[ProgramCase]:
    return [
        ProgramCase(
            case_id="tv_01_trunc_div_mod_and_arith",
            spec_src="""
spec fn mix(a: i64, b: i64) -> i64
    requires { a >= -1000 && a <= 1000 && b >= -100 && b <= 100 && b != 0 }
    ensures { result == ((a / b) * 3) + (a % b) - (-a) }

spec fn main() -> i64
    ensures { result >= -100000 && result <= 100000 }
""",
            impl_src="""
fn mix(a: i64, b: i64) -> i64 {
    let q = a / b;
    let r = a % b;
    let neg_a = -a;
    return (q * 3) + r - neg_a;
}

fn main() -> i64 {
    let r1 = mix(-7, 2);
    let r2 = mix(7, -2);
    let r3 = mix(-7, -2);
    let r4 = mix(0, -1);
    let r5 = mix(100, 7);
    return (r1 * 17) + (r2 * 13) + (r3 * 7) + (r4 * 3) + r5;
}
""",
        ),
        ProgramCase(
            case_id="tv_02_i64_extrema_boundaries",
            spec_src="""
spec fn safe_abs(x: i64) -> i64
    ensures { result >= 0 }

spec fn main() -> i64
    ensures { result >= i64::MIN }
""",
            impl_src="""
fn safe_abs(x: i64) -> i64 {
    if x == i64::MIN {
        return 0;
    } else {
        return if x < 0 { -x } else { x };
    }
}

fn main() -> i64 {
    let sum_ext = i64::MIN + i64::MAX;
    let half_min = i64::MIN / 2;
    let rem_min = i64::MIN % 2;
    let neg_max = i64::MAX / -1;
    let rem_max = i64::MAX % -1;
    let a1 = safe_abs(i64::MIN);
    let a2 = safe_abs(i64::MIN + 1);
    let check = (half_min + 4611686018427387904) + rem_min + (neg_max + i64::MAX) + rem_max + a1 + (a2 - i64::MAX);
    return sum_ext + check;
}
""",
        ),
        ProgramCase(
            case_id="tv_03_nested_calls_shadowing_collisions",
            spec_src="""
spec fn __call_g_1(ax_sym_1: i64) -> i64
    requires { ax_sym_1 >= -1000 && ax_sym_1 <= 1000 }
    ensures { result == ax_sym_1 + 10 }

spec fn branch_shadow(x: i64, f: bool) -> i64
    requires { x >= -1000 && x <= 1000 }
    ensures { result >= -2020 && result <= 2020 }

spec fn main() -> i64
    ensures { result >= -10000 && result <= 10000 }
""",
            impl_src="""
fn __call_g_1(ax_sym_1: i64) -> i64 {
    let ax_call_1 = ax_sym_1 + 5;
    let ax_sym_1 = ax_call_1 + 5;
    return ax_sym_1;
}

fn branch_shadow(x: i64, f: bool) -> i64 {
    let _discard = __call_g_1(x);
    if f {
        let x = 999;
        if x < 0 {
            return x;
        }
    }
    let y = if f { __call_g_1(x) } else { x - 3 };
    return y + x;
}

fn main() -> i64 {
    let a = branch_shadow(-7, true);
    let b = branch_shadow(-7, false);
    let c = branch_shadow(42, true);
    return a + b + c;
}
""",
        ),
        ProgramCase(
            case_id="tv_04_bool_logic_short_circuit_true",
            spec_src="""
spec fn check_all(a: i64, b: i64) -> bool
    ensures { result == true }

spec fn main() -> bool
    ensures { result == true }
""",
            impl_src="""
fn check_all(a: i64, b: i64) -> bool {
    let g_and = b != 0 && !(a == i64::MIN && b == -1) && (a / b <= 0 || a / b > 0);
    let g_or = b == 0 || (a == i64::MIN && b == -1) || (a % b >= i64::MIN && a % b <= i64::MAX);
    let g_imp = (b != 0 && !(a == i64::MIN && b == -1)) => (a / b == a / b);
    let cmp = (a < b || a == b || a > b) && !(a != a) && (a <= a) && (b >= b);
    return (g_and || b == 0 || (a == i64::MIN && b == -1)) && g_or && g_imp && cmp;
}

fn main() -> bool {
    let t1 = check_all(-7, 2);
    let t2 = check_all(10, 0);
    let t3 = check_all(i64::MIN, -1);
    return t1 && t2 && t3;
}
""",
        ),
        ProgramCase(
            case_id="tv_05_bool_logic_short_circuit_false",
            spec_src="""
spec fn neg_test(a: i64, b: i64) -> bool
    ensures { result == false }

spec fn main() -> bool
    ensures { result == false }
""",
            impl_src="""
fn neg_test(a: i64, b: i64) -> bool {
    let ok = (a < b) => (b > a);
    let bad = (a == b) && (a != b);
    return !ok || bad;
}

fn main() -> bool {
    let f1 = neg_test(-7, 2);
    let f2 = neg_test(5, 5);
    return f1 || f2;
}
""",
        ),
    ]


def _gen_safe_i64_expr(rng: random.Random, depth: int, vars_i64: list[str], vars_bool: list[str]) -> str:
    if depth <= 0:
        if rng.random() < 0.65:
            return rng.choice(vars_i64)
        return str(rng.choice([-7, -3, -1, 0, 1, 2, 3, 7]))
    choice = rng.randint(0, 5)
    if choice == 0:
        return f"(-({_gen_safe_i64_expr(rng, depth - 1, vars_i64, vars_bool)}))"
    if choice == 1:
        op = rng.choice(["+", "-"])
        lhs = _gen_safe_i64_expr(rng, depth - 1, vars_i64, vars_bool)
        rhs = _gen_safe_i64_expr(rng, depth - 1, vars_i64, vars_bool)
        return f"({lhs} {op} {rhs})"
    if choice == 2:
        lhs = _gen_safe_i64_expr(rng, depth - 1, vars_i64, vars_bool)
        k = rng.choice([-3, -2, -1, 1, 2, 3])
        return f"({lhs} * {k})"
    if choice == 3:
        lhs = _gen_safe_i64_expr(rng, depth - 1, vars_i64, vars_bool)
        d = rng.choice([-5, -3, -2, 2, 3, 5])
        op = rng.choice(["/", "%"])
        return f"({lhs} {op} {d})"
    if choice == 4:
        cond = _gen_safe_bool_expr(rng, depth - 1, vars_i64, vars_bool)
        t = _gen_safe_i64_expr(rng, depth - 1, vars_i64, vars_bool)
        e = _gen_safe_i64_expr(rng, depth - 1, vars_i64, vars_bool)
        return f"(if {cond} {{ {t} }} else {{ {e} }})"
    return rng.choice(vars_i64)


def _gen_safe_bool_expr(rng: random.Random, depth: int, vars_i64: list[str], vars_bool: list[str]) -> str:
    if depth <= 0:
        return rng.choice(vars_bool) if rng.random() < 0.7 else rng.choice(["true", "false"])
    choice = rng.randint(0, 3)
    if choice == 0:
        return f"(!({_gen_safe_bool_expr(rng, depth - 1, vars_i64, vars_bool)}))"
    if choice == 1:
        op = rng.choice(["<", "<=", ">", ">=", "==", "!="])
        lhs = _gen_safe_i64_expr(rng, depth - 1, vars_i64, vars_bool)
        rhs = _gen_safe_i64_expr(rng, depth - 1, vars_i64, vars_bool)
        return f"({lhs} {op} {rhs})"
    if choice == 2:
        op = rng.choice(["&&", "||", "=>"])
        lhs = _gen_safe_bool_expr(rng, depth - 1, vars_i64, vars_bool)
        rhs = _gen_safe_bool_expr(rng, depth - 1, vars_i64, vars_bool)
        return f"({lhs} {op} {rhs})"
    cond = _gen_safe_bool_expr(rng, depth - 1, vars_i64, vars_bool)
    t = _gen_safe_bool_expr(rng, depth - 1, vars_i64, vars_bool)
    e = _gen_safe_bool_expr(rng, depth - 1, vars_i64, vars_bool)
    return f"(if {cond} {{ {t} }} else {{ {e} }})"


def _generated_cases(seed: int, count: int) -> list[ProgramCase]:
    rng = random.Random(seed)  # noqa: S311
    cases: list[ProgramCase] = []
    vectors: list[tuple[int, int, str]] = [
        (-50, -7, "true"),
        (-7, 2, "false"),
        (0, -1, "true"),
        (1, 0, "false"),
        (7, -3, "true"),
        (50, 11, "false"),
    ]
    for idx in range(count):
        e1 = _gen_safe_i64_expr(rng, 2, ["x", "y"], ["f"])
        c1 = _gen_safe_bool_expr(rng, 2, ["x", "y", "t1"], ["f"])
        e2 = _gen_safe_i64_expr(rng, 2, ["x", "y", "t1"], ["f"])
        e3 = _gen_safe_i64_expr(rng, 2, ["x", "y", "t1"], ["f"])
        call_lines = []
        sum_terms = []
        for v_idx, (vx, vy, vf) in enumerate(vectors):
            call_lines.append(f"    let r{v_idx} = gen_fn({vx}, {vy}, {vf});")
            sum_terms.append(f"(r{v_idx} * {v_idx + 1})")
        spec_src = """
spec fn gen_fn(x: i64, y: i64, f: bool) -> i64
    requires { x >= -100 && x <= 100 && y >= -100 && y <= 100 }
    ensures { result >= -100000000 && result <= 100000000 }

spec fn main() -> i64
    ensures { result >= i64::MIN }
"""
        impl_src = (
            f"fn gen_fn(x: i64, y: i64, f: bool) -> i64 {{\n"
            f"    let t1 = {e1};\n"
            f"    if {c1} {{\n"
            f"        let x = {e2};\n"
            f"        return x;\n"
            f"    }} else {{\n"
            f"        return {e3};\n"
            f"    }}\n"
            f"}}\n\n"
            f"fn main() -> i64 {{\n"
            + "\n".join(call_lines)
            + f"\n    return {' + '.join(sum_terms)};\n"
            + "}\n"
        )
        cases.append(ProgramCase(case_id=f"tv_gen_{idx + 1:02d}", spec_src=spec_src, impl_src=impl_src))
    return cases


def _trap_cases() -> list[tuple[str, str, str, str]]:
    """Returns (case_id, spec_src, impl_src, blood_trap_expr) for runtime trap agreement."""
    return [
        (
            "trap_01_div_zero",
            "spec fn main() -> i64 ensures { result >= i64::MIN }",
            "fn main() -> i64 { let d = 0; return 1 / d; }",
            "let s_1: i64 = 0i64\n    return (1i64 / s_1)",
        ),
        (
            "trap_02_i64_min_div_neg1",
            "spec fn main() -> i64 ensures { result >= i64::MIN }",
            "fn main() -> i64 { let a = i64::MIN; let b = -1; return a / b; }",
            "let s_1: i64 = (-9223372036854775807i64 - 1i64)\n    let s_2: i64 = (-1i64)\n    return (s_1 / s_2)",
        ),
        (
            "trap_03_i64_min_mod_neg1",
            "spec fn main() -> i64 ensures { result >= i64::MIN }",
            "fn main() -> i64 { let a = i64::MIN; let b = -1; return a % b; }",
            "let s_1: i64 = (-9223372036854775807i64 - 1i64)\n    let s_2: i64 = (-1i64)\n    return (s_1 % s_2)",
        ),
        (
            "trap_04_add_overflow",
            "spec fn main() -> i64 ensures { result >= i64::MIN }",
            "fn main() -> i64 { let a = i64::MAX; return a + 1; }",
            "let s_1: i64 = 9223372036854775807i64\n    return (s_1 + 1i64)",
        ),
        (
            "trap_05_neg_i64_min",
            "spec fn main() -> i64 ensures { result >= i64::MIN }",
            "fn main() -> i64 { let a = i64::MIN; return -a; }",
            "let s_1: i64 = (-9223372036854775807i64 - 1i64)\n    return (-s_1)",
        ),
    ]


def _run_blood_axiom(blood_bin: str, args: list[str], cwd: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(  # noqa: S603
        [blood_bin, "axiom", *args],
        cwd=str(cwd),
        capture_output=True,
        text=True,
        timeout=90,
        check=False,
    )


def _format_expected(val: object) -> str:
    if isinstance(val, bool):
        return "true" if val else "false"
    return str(val)


def run_translation_validation(blood_bin: str, seed: int, gen_count: int, blood_compiler: str | None) -> int:
    all_cases = _curated_cases() + _generated_cases(seed, gen_count)
    failures: list[str] = []
    passed = 0

    with tempfile.TemporaryDirectory(prefix="axiom_tv_") as tmp_dir:
        tmp = Path(tmp_dir)
        cfg_p = tmp / "strict.json"
        init_res = _run_blood_axiom(blood_bin, ["init-config", "--config", str(cfg_p)], tmp)
        if init_res.returncode != 0:
            print(f"[TV] FAIL: init-config failed: {init_res.stdout} {init_res.stderr}")
            return 1

        # 1 & 2. Verified Curated + Seeded Generated Programs: VIRExec(P) == NativeExec(compile(P))
        for case in all_cases:
            try:
                vir_fns = lower_to_vir(parse_spec(case.spec_src), parse_impl(case.impl_src))
                vir_map = {f.name: f for f in vir_fns}
                vir_res = eval_vir_function(
                    vir_map[case.entry_fn], [], vir_map, enforce_callee_preconds=True
                )
            except Exception as exc:
                failures.append(f"[{case.case_id}] VIR eval failed: {exc}")
                continue

            sp = tmp / f"{case.case_id}.spec.ax"
            im = tmp / f"{case.case_id}.impl.ax"
            lk = tmp / f"{case.case_id}.lock"
            exe = tmp / (f"{case.case_id}.exe" if os.name == "nt" else case.case_id)
            sp.write_text(case.spec_src.strip() + "\n", encoding="utf-8")
            im.write_text(case.impl_src.strip() + "\n", encoding="utf-8")

            app = _run_blood_axiom(blood_bin, ["approve", str(sp), "--lock", str(lk), "--config", str(cfg_p)], tmp)
            if app.returncode != 0:
                failures.append(f"[{case.case_id}] approve failed: {app.stdout} {app.stderr}")
                continue

            bld = _run_blood_axiom(
                blood_bin,
                ["build", str(sp), str(im), "--config", str(cfg_p), "--lock", str(lk), "-o", str(exe)],
                tmp,
            )
            if bld.returncode != 0 or not exe.exists():
                failures.append(f"[{case.case_id}] build failed: {bld.stdout} {bld.stderr}")
                continue

            run = subprocess.run([str(exe)], capture_output=True, text=True, timeout=30, check=False)  # noqa: S603
            expected_str = _format_expected(vir_res)
            actual_str = run.stdout.strip()
            if run.returncode == 0 and actual_str == expected_str:
                print(f"  [OK] {case.case_id}: VIRExec == NativeExec == {expected_str}")
                passed += 1
            else:
                failures.append(
                    f"[{case.case_id}] MISMATCH: VIRExec={expected_str!r}, "
                    f"NativeExec={actual_str!r} (rc={run.returncode})"
                )

        # 3. Runtime Trap Agreement: VIR traps, Axiom build refuses fail-closed, guarded Blood traps!
        for tid, sp_src, im_src, blood_body in _trap_cases():
            vir_fns = lower_to_vir(parse_spec(sp_src), parse_impl(im_src))
            vir_map = {f.name: f for f in vir_fns}
            vir_trapped = False
            try:
                eval_vir_function(vir_map["main"], [], vir_map, enforce_callee_preconds=True)
            except VirRuntimeTrap:
                vir_trapped = True

            sp = tmp / f"{tid}.spec.ax"
            im = tmp / f"{tid}.impl.ax"
            lk = tmp / f"{tid}.lock"
            exe = tmp / (f"{tid}.exe" if os.name == "nt" else tid)
            sp.write_text(sp_src + "\n", encoding="utf-8")
            im.write_text(im_src + "\n", encoding="utf-8")
            _run_blood_axiom(blood_bin, ["approve", str(sp), "--lock", str(lk), "--config", str(cfg_p)], tmp)
            bld = _run_blood_axiom(
                blood_bin,
                ["build", str(sp), str(im), "--config", str(cfg_p), "--lock", str(lk), "-o", str(exe)],
                tmp,
            )
            build_refused = bld.returncode != 0 and not exe.exists()

            native_trap_ok = True
            if blood_compiler:
                tdir = tmp / f"bl_{tid}"
                tdir.mkdir(exist_ok=True)
                (tdir / "package.blood").write_text('Package { name: "trap_check" }\n', encoding="utf-8")
                (tdir / "main.blood").write_text(
                    "namespace trap_check;\n"
                    f"priv fn ax_main() -> i64 {{\n    {blood_body}\n}}\n"
                    "pub fn main() -> u8 {\n"
                    "    provide { std.sys.Host } {\n"
                    "        let v = ax_main()\n"
                    "        let out: str = \"\"\n"
                    "        std.text.push_i64(mut out, v)\n"
                    "        let _ = try std.sys.Stdio.write_out(out)\n"
                    "        0u8\n"
                    "    }\n"
                    "}\n",
                    encoding="utf-8",
                )
                texe = tdir / ("trap_bin.exe" if os.name == "nt" else "trap_bin")
                cb = subprocess.run(  # noqa: S603
                    [blood_compiler, "build", "--dev", "trap_check.main", "-o", str(texe)],
                    cwd=str(tdir),
                    capture_output=True,
                    text=True,
                    timeout=90,
                    check=False,
                )
                if cb.returncode != 0 or not texe.exists():
                    native_trap_ok = False
                    failures.append(f"[{tid}] blood trap harness compile failed: {cb.stdout} {cb.stderr}")
                else:
                    trun = subprocess.run([str(texe)], capture_output=True, text=True, timeout=15, check=False)  # noqa: S603
                    if trun.returncode == 0:
                        native_trap_ok = False
                        failures.append(
                            f"[{tid}] TRAP MISMATCH: VIRExec trapped, but native Blood exited 0 with {trun.stdout!r}"
                        )

            if vir_trapped and build_refused and native_trap_ok:
                print(
                    f"  [OK] {tid}: VIRExec=RuntimeTrap, build=Refused"
                    + (", NativeBlood=Trapped" if blood_compiler else "")
                )
                passed += 1
            elif not vir_trapped or not build_refused:
                failures.append(f"[{tid}] vir_trapped={vir_trapped}, build_refused={build_refused}")

    print(f"\n[TRANSLATION VALIDATION] {passed} programs validated, {len(failures)} failed.")
    for f in failures:
        print(f"  FAIL: {f}")
    return 0 if not failures else 1


def main() -> int:
    ap = argparse.ArgumentParser(description="Axiom Systematic VIR-to-Native Translation Validation")
    ap.add_argument("--blood-bin", required=True, help="Path to compiled blood-axiom executable")
    ap.add_argument("--blood-compiler", default=None, help="Optional path to base blood compiler for native trap checks")
    ap.add_argument("--seed", type=int, default=20260401, help="Deterministic RNG seed for generated programs")
    ap.add_argument("--generated", type=int, default=6, help="Number of seeded generated multi-vector programs")
    args = ap.parse_args()
    return run_translation_validation(args.blood_bin, args.seed, args.generated, args.blood_compiler)


if __name__ == "__main__":
    sys.exit(main())
