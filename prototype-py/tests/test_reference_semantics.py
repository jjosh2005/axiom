"""Source-to-VC soundness audit against the executable reference semantics.

Verifies:
  1. Direct recursion, mutual recursion, and unimplemented spec calls are rejected fail-closed.
  2. Every Verified function satisfies its contract without trapping on concrete Hypothesis inputs
     (including i64 boundary values).
  3. Z3 counterexamples for Refuted functions genuinely trap or violate `ensures` when executed
     directly in the ground-truth reference interpreter.
"""

from __future__ import annotations

import sys
import unittest
from pathlib import Path
from typing import ClassVar

from hypothesis import given, settings
from hypothesis import strategies as st

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from axiom.ast_nodes import FnImpl, FnSpec
from axiom.parser import I64_MAX, I64_MIN, parse_impl, parse_spec
from axiom.semantics import (
    RuntimeTrap,
    Value,
    check_postconditions_concrete,
    check_preconditions_concrete,
    eval_function,
)
from axiom.vcgen import VerifyStatus, verify_function
from axiom.vir import TypeCheckError, check_spec_file, lower_to_vir

I64_STRATEGY = st.one_of(
    st.sampled_from([I64_MIN, I64_MIN + 1, -100, -7, -2, -1, 0, 1, 2, 7, 100, I64_MAX - 1, I64_MAX]),
    st.integers(min_value=I64_MIN, max_value=I64_MAX),
)


class TestSourceToVCSoundnessAudit(unittest.TestCase):
    _specs: ClassVar[dict[str, FnSpec]] = {}
    _impl_map: ClassVar[dict[str, FnImpl]] = {}

    @classmethod
    def setUpClass(cls) -> None:
        spec = parse_spec(
            """
            spec fn safe_abs(a: i64) -> i64
                requires { a > i64::MIN }
                ensures { result >= 0 && (a >= 0 => result == a) && (a < 0 => result == -a) }

            spec fn safe_div_mod_sum(a: i64, b: i64) -> i64
                requires { b != 0 && !(a == i64::MIN && b == -1) && a >= -1000000 && a <= 1000000 }
                ensures { result == (a / b) + (a % b) }

            spec fn let_shadow_and_guard(a: i64, b: i64, f: bool) -> i64
                requires { a > i64::MIN && a < i64::MAX }
                ensures { result >= 0 }
            """
        )
        impl = parse_impl(
            """
            fn safe_abs(a: i64) -> i64 {
                if a < 0 { return -a; } else { return a; }
            }

            fn safe_div_mod_sum(a: i64, b: i64) -> i64 {
                let q = a / b;
                let r = a % b;
                return q + r;
            }

            fn let_shadow_and_guard(a: i64, b: i64, f: bool) -> i64 {
                let a = safe_abs(a);
                let ok = b != 0 && !(a == i64::MIN && b == -1) && (a / b >= 0);
                let bonus = if f && ok { 1 } else { 0 };
                return if a < i64::MAX { a + bonus } else { a };
            }
            """
        )
        cls._specs = check_spec_file(spec)
        cls._impl_map = {f.name: f for f in impl.functions}
        vir = lower_to_vir(spec, impl)
        for fn_ir in vir:
            res = verify_function(fn_ir, cls._specs)
            if res.status != VerifyStatus.VERIFIED:
                raise AssertionError(f"Expected VERIFIED for {fn_ir.name}, got {res.status}")

    def test_01_direct_recursion_rejected_fail_closed(self) -> None:
        spec = parse_spec(
            """
            spec fn lie(x: i64) -> i64
                ensures { result == 42 }
            """
        )
        impl = parse_impl(
            """
            fn lie(x: i64) -> i64 {
                return lie(x);
            }
            """
        )
        with self.assertRaises(TypeCheckError) as ctx:
            lower_to_vir(spec, impl)
        self.assertIn("recursion cycle", str(ctx.exception))

    def test_02_mutual_recursion_rejected_fail_closed(self) -> None:
        spec = parse_spec(
            """
            spec fn ping(x: i64) -> i64
                ensures { result == 1 }
            spec fn pong(x: i64) -> i64
                ensures { result == 1 }
            """
        )
        impl = parse_impl(
            """
            fn ping(x: i64) -> i64 { return pong(x); }
            fn pong(x: i64) -> i64 { return ping(x); }
            """
        )
        with self.assertRaises(TypeCheckError) as ctx:
            lower_to_vir(spec, impl)
        self.assertIn("recursion cycle", str(ctx.exception))

    def test_03_unimplemented_spec_callee_rejected_fail_closed(self) -> None:
        spec = parse_spec(
            """
            spec fn unverified_oracle(x: i64) -> i64
                ensures { result == 999 }
            spec fn caller(x: i64) -> i64
                ensures { result == 999 }
            """
        )
        impl = parse_impl(
            """
            fn caller(x: i64) -> i64 {
                return unverified_oracle(x);
            }
            """
        )
        with self.assertRaises(TypeCheckError) as ctx:
            lower_to_vir(spec, impl)
        self.assertIn("no implementation", str(ctx.exception))

    @settings(max_examples=120, deadline=None)
    @given(x=I64_STRATEGY, y=I64_STRATEGY, flag=st.booleans())
    def test_04_verified_programs_match_reference_semantics_without_trapping(
        self, x: int, y: int, flag: bool
    ) -> None:
        # Concretely evaluate each pre-verified function on Hypothesis inputs when requires holds
        cases: list[tuple[str, list[Value]]] = [
            ("safe_abs", [x]),
            ("safe_div_mod_sum", [x, y]),
            ("let_shadow_and_guard", [x, y, flag]),
        ]
        for fname, args in cases:
            if check_preconditions_concrete(self._specs[fname], args):
                ret = eval_function(self._impl_map[fname], args, self._impl_map)
                self.assertTrue(
                    check_postconditions_concrete(self._specs[fname], args, ret),
                    f"Reference semantics violated postcondition for {fname}({args}) -> {ret}",
                )

    def test_05_refuted_counterexamples_genuinely_fail_in_reference_semantics(self) -> None:
        buggy_cases = [
            # 1. I64_MIN % -1 hardware trap
            (
                "spec fn bad_mod(a: i64, b: i64) -> i64 requires { b != 0 } ensures { result >= i64::MIN }",
                "fn bad_mod(a: i64, b: i64) -> i64 { return a % b; }",
                "bad_mod",
            ),
            # 2. Signed addition overflow
            (
                "spec fn bad_add(a: i64) -> i64 requires { a >= 0 } ensures { result >= a }",
                "fn bad_add(a: i64) -> i64 { return a + 1; }",
                "bad_add",
            ),
            # 3. Postcondition violation
            (
                "spec fn wrong_abs(a: i64) -> i64 requires { a > i64::MIN } ensures { result >= 0 }",
                "fn wrong_abs(a: i64) -> i64 { return a; }",
                "wrong_abs",
            ),
            # 4. Wrong short-circuit order (divides before checking b != 0)
            (
                "spec fn bad_sc(a: i64, b: i64) -> bool requires { a > i64::MIN } ensures { true }",
                "fn bad_sc(a: i64, b: i64) -> bool { return (a / b) > 0 && b != 0; }",
                "bad_sc",
            ),
        ]
        for s_src, i_src, fname in buggy_cases:
            sf = parse_spec(s_src)
            im = parse_impl(i_src)
            specs = check_spec_file(sf)
            impl_map = {f.name: f for f in im.functions}
            vr = verify_function(lower_to_vir(sf, im)[0], specs)
            self.assertEqual(vr.status, VerifyStatus.REFUTED, f"Expected Refuted for {fname}")

            refuted_obs = [ob for ob in vr.obligations if ob.status == VerifyStatus.REFUTED]
            self.assertGreater(len(refuted_obs), 0)
            ce = refuted_obs[0].counterexample
            self.assertIsNotNone(ce, f"Missing counterexample for {fname}")
            assert ce is not None

            args: list[Value] = []
            for p in specs[fname].params:
                raw_v = ce[p.name]
                if p.type_name == "i64":
                    assert isinstance(raw_v, int) and not isinstance(raw_v, bool)
                    args.append(raw_v)
                else:
                    assert isinstance(raw_v, bool)
                    args.append(raw_v)

            # Counterexample MUST satisfy preconditions...
            self.assertTrue(
                check_preconditions_concrete(specs[fname], args),
                f"Counterexample {ce} does not satisfy requires of {fname}",
            )
            # ...and MUST either trap OR violate postconditions in concrete execution!
            trapped = False
            post_ok = True
            try:
                ret = eval_function(impl_map[fname], args, impl_map)
                post_ok = check_postconditions_concrete(specs[fname], args, ret)
            except RuntimeTrap:
                trapped = True
            self.assertTrue(
                trapped or not post_ok,
                f"Z3 counterexample {ce} for {fname} unexpectedly succeeded in reference semantics!",
            )


if __name__ == "__main__":
    unittest.main(verbosity=2)
