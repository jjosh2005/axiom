"""Massive Hypothesis fuzzing, differential soundness, and SIS security red-team test suite."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

from hypothesis import given, settings, strategies as st

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from axiom.parser import I64_MAX, I64_MIN, ParseError, parse_impl, parse_spec
from axiom.sis import (
    ConsistencyStatus,
    approve_spec_file,
    check_refinement,
    check_spec_approval,
    check_spec_consistency,
    impl_canonical_hash,
    spec_merkle_hash,
    validate_proof_artifact,
    write_proof_artifact,
)
from axiom.vcgen import VerifyStatus, verify_function
from axiom.vir import TypeCheckError, check_spec_file, lower_to_vir


def py_trunc_div(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return -q if (a < 0) ^ (b < 0) else q


def py_trunc_mod(a: int, b: int) -> int:
    return a - py_trunc_div(a, b) * b


class TestAxiomFuzzAndSecurity(unittest.TestCase):
    def setUp(self) -> None:
        self.tmpdir = tempfile.TemporaryDirectory()
        self.tmp = Path(self.tmpdir.name)

    def tearDown(self) -> None:
        self.tmpdir.cleanup()

    # --- 1. Parser Crash / DoS / Arbitrary Input Fuzzing ---

    @settings(max_examples=200, deadline=None)
    @given(st.text(max_size=200))
    def test_fuzz_parser_never_crashes_on_arbitrary_text(self, text: str) -> None:
        """Arbitrary Unicode/ASCII input must either parse or raise ParseError (never unhandled crash)."""
        try:
            parse_spec(text)
        except ParseError:
            pass
        try:
            parse_impl(text)
        except ParseError:
            pass

    @settings(max_examples=100, deadline=None)
    @given(
        st.lists(
            st.sampled_from(
                [
                    "spec", "fn", "let", "if", "else", "return", "true", "false",
                    "needs", "modifies", "requires", "ensures", "mut", "version",
                    "(", ")", "{", "}", ",", ":", ";", "+", "-", "*", "/", "%",
                    "<", "<=", ">", ">=", "==", "!=", "&&", "||", "=>", "!", "=",
                    "::", "i64", "bool", "x", "y", "result", "0", "1", "9223372036854775808",
                    '"1.0"', "// comment\n",
                ]
            ),
            min_size=1,
            max_size=40,
        )
    )
    def test_fuzz_parser_random_token_soup(self, toks: list[str]) -> None:
        src = " ".join(toks)
        try:
            sf = parse_spec(src)
            try:
                check_spec_file(sf)
            except TypeCheckError:
                pass
        except ParseError:
            pass
        try:
            parse_impl(src)
        except ParseError:
            pass

    def test_security_deep_nesting_dos_rejected_cleanly(self) -> None:
        """Deeply nested parentheses must raise ParseError instead of RecursionError."""
        depth = 500
        expr = "(" * depth + "x" + ")" * depth
        src = f"spec fn f(x: i64) -> i64 ensures {{ result == {expr} }}"
        with self.assertRaises(ParseError):
            parse_spec(src)

    def test_security_extreme_integer_literals(self) -> None:
        # Valid literal I64_MIN
        sf = parse_spec("spec fn f() -> i64 ensures { result == -9223372036854775808 }")
        im = parse_impl("fn f() -> i64 { return i64::MIN; }")
        vr = verify_function(lower_to_vir(sf, im)[0], check_spec_file(sf))
        self.assertEqual(vr.status, VerifyStatus.VERIFIED)

        # Out-of-range positive literal (I64_MAX + 1) must be rejected by parser or typechecker!
        with self.assertRaises((ParseError, TypeCheckError)):
            sf_big = parse_spec("spec fn f() -> i64 ensures { result == 9223372036854775808 }")
            check_spec_file(sf_big)

        # Out-of-range huge literal
        with self.assertRaises((ParseError, TypeCheckError)):
            sf_huge = parse_spec("spec fn f() -> i64 ensures { result == 99999999999999999999999999 }")
            check_spec_file(sf_huge)

    # --- 2. Differential Soundness Fuzzing (Z3 vs. Python Runtime Ground Truth) ---

    @settings(max_examples=40, deadline=None)
    @given(
        a=st.integers(min_value=-1000, max_value=1000),
        b=st.integers(min_value=-1000, max_value=1000).filter(lambda v: v != 0),
    )
    def test_fuzz_differential_trunc_div_and_mod(self, a: int, b: int) -> None:
        q = py_trunc_div(a, b)
        r = py_trunc_mod(a, b)
        spec = parse_spec(
            f"""
            spec fn d() -> i64 ensures {{ result == {q} }}
            spec fn m() -> i64 ensures {{ result == {r} }}
            """
        )
        impl = parse_impl(
            f"""
            fn d() -> i64 {{ return {a} / {b}; }}
            fn m() -> i64 {{ return {a} % {b}; }}
            """
        )
        all_specs = check_spec_file(spec)
        vir = lower_to_vir(spec, impl)
        self.assertEqual(verify_function(vir[0], all_specs).status, VerifyStatus.VERIFIED)
        self.assertEqual(verify_function(vir[1], all_specs).status, VerifyStatus.VERIFIED)

    @settings(max_examples=30, deadline=None)
    @given(
        lo=st.integers(min_value=-100, max_value=0),
        hi=st.integers(min_value=1, max_value=100),
    )
    def test_fuzz_clamp_specification_and_refinement(self, lo: int, hi: int) -> None:
        spec = parse_spec(
            f"""
            spec fn clamp_v(x: i64) -> i64
                ensures {{
                    result >= {lo} && result <= {hi}
                    (x < {lo} => result == {lo})
                    (x > {hi} => result == {hi})
                    (x >= {lo} && x <= {hi} => result == x)
                }}
            """
        )
        impl = parse_impl(
            f"""
            fn clamp_v(x: i64) -> i64 {{
                if x < {lo} {{
                    return {lo};
                }} else if x > {hi} {{
                    return {hi};
                }} else {{
                    return x;
                }}
            }}
            """
        )
        all_specs = check_spec_file(spec)
        vir = lower_to_vir(spec, impl)
        self.assertEqual(verify_function(vir[0], all_specs).status, VerifyStatus.VERIFIED)

        # Weakened clamp (drops upper bound) must be rejected by refinement!
        weak = parse_spec(f"spec fn clamp_v(x: i64) -> i64 ensures {{ result >= {lo} }}")
        ref = check_refinement(spec.functions[0], weak.functions[0])
        self.assertFalse(ref.is_refinement)

    # --- 3. Arithmetic Overflow Boundary Torture Matrix ---

    def test_overflow_torture_matrix(self) -> None:
        cases = [
            # (spec, impl, expected_status)
            ("spec fn f() -> i64 ensures { result >= 0 }", "fn f() -> i64 { return i64::MAX + 1; }", VerifyStatus.REFUTED),
            ("spec fn f() -> i64 ensures { result <= 0 }", "fn f() -> i64 { return i64::MIN - 1; }", VerifyStatus.REFUTED),
            ("spec fn f() -> i64 ensures { result >= 0 }", "fn f() -> i64 { return i64::MIN / -1; }", VerifyStatus.REFUTED),
            ("spec fn f() -> i64 ensures { result >= 0 }", "fn f() -> i64 { return i64::MIN * -1; }", VerifyStatus.REFUTED),
            ("spec fn f() -> i64 ensures { result >= 0 }", "fn f() -> i64 { return -i64::MIN; }", VerifyStatus.REFUTED),
            ("spec fn f() -> i64 ensures { result == 0 }", "fn f() -> i64 { return 1 / 0; }", VerifyStatus.REFUTED),
            ("spec fn f() -> i64 ensures { result == 0 }", "fn f() -> i64 { return 1 % 0; }", VerifyStatus.REFUTED),
            ("spec fn f() -> i64 ensures { result > 0 }", "fn f() -> i64 { return 10000000000 * 10000000000; }", VerifyStatus.REFUTED),
            # Exact safe boundary cases -> VERIFIED
            ("spec fn f() -> i64 ensures { result == i64::MAX }", "fn f() -> i64 { return (i64::MAX - 1) + 1; }", VerifyStatus.VERIFIED),
            ("spec fn f() -> i64 ensures { result == i64::MIN }", "fn f() -> i64 { return (i64::MIN + 1) - 1; }", VerifyStatus.VERIFIED),
            ("spec fn f() -> i64 ensures { result == i64::MAX }", "fn f() -> i64 { return -(i64::MIN + 1); }", VerifyStatus.VERIFIED),
        ]
        for idx, (s_src, i_src, expected) in enumerate(cases):
            sf = parse_spec(s_src)
            im = parse_impl(i_src)
            vr = verify_function(lower_to_vir(sf, im)[0], check_spec_file(sf))
            self.assertEqual(vr.status, expected, f"Overflow case {idx} failed: {i_src}")

    # --- 4. SMT-LIB2 Reserved Keyword & Identifier Collision Attacks ---

    def test_security_smt_keyword_param_names(self) -> None:
        """Parameters named after SMT-LIB2 keywords must not break Z3 or allow injection."""
        sf = parse_spec(
            """
            spec fn kw_test(and: i64, div: i64, ite: i64) -> i64
                requires { and >= 0 && and <= 100 && div >= 0 && div <= 100 && ite >= 0 && ite <= 100 }
                ensures { result == and + div + ite }
            """
        )
        im = parse_impl(
            """
            fn kw_test(and: i64, div: i64, ite: i64) -> i64 {
                return and + div + ite;
            }
            """
        )
        vr = verify_function(lower_to_vir(sf, im)[0], check_spec_file(sf))
        self.assertEqual(vr.status, VerifyStatus.VERIFIED)

    # --- 5. SIS Cryptographic Tampering & Merkle Hash Attacks ---

    def test_security_merkle_hash_invariance_and_sensitivity(self) -> None:
        s_base = parse_spec("spec fn sub(a: i64, b: i64) -> i64 requires { a > b } ensures { result == a - b }")
        s_alpha = parse_spec("spec fn sub(x: i64, y: i64) -> i64 requires { x > y } ensures { result == x - y }")
        s_swapped = parse_spec("spec fn sub(a: i64, b: i64) -> i64 requires { b > a } ensures { result == a - b }")
        s_op = parse_spec("spec fn sub(a: i64, b: i64) -> i64 requires { a >= b } ensures { result == a - b }")
        s_eff = parse_spec("spec fn sub(a: i64, b: i64) -> i64 needs { Clock } requires { a > b } ensures { result == a - b }")

        h_base = spec_merkle_hash(s_base.functions[0], check_spec_file(s_base))
        h_alpha = spec_merkle_hash(s_alpha.functions[0], check_spec_file(s_alpha))
        h_swapped = spec_merkle_hash(s_swapped.functions[0], check_spec_file(s_swapped))
        h_op = spec_merkle_hash(s_op.functions[0], check_spec_file(s_op))
        h_eff = spec_merkle_hash(s_eff.functions[0], check_spec_file(s_eff))

        self.assertEqual(h_base, h_alpha)
        self.assertNotEqual(h_base, h_swapped)
        self.assertNotEqual(h_base, h_op)
        self.assertNotEqual(h_base, h_eff)

    def test_security_proof_forgery_and_replay_attacks(self) -> None:
        sf = parse_spec("spec fn f(x: i64) -> i64 requires { x < i64::MAX } ensures { result == x + 1 }")
        im = parse_impl("fn f(x: i64) -> i64 { return x + 1; }")
        lock_p = self.tmp / "f.sis.lock"
        proof_p = self.tmp / "f.proof.json"

        approve_spec_file(sf, lock_p)
        vr = verify_function(lower_to_vir(sf, im)[0], check_spec_file(sf))
        write_proof_artifact(sf, im, [vr], proof_p)
        self.assertTrue(validate_proof_artifact(sf, im, lock_p, proof_p).valid)

        orig_data = json.loads(proof_p.read_text(encoding="utf-8"))

        # Attack 1: Flip 1 hex char in proof_hash
        bad1 = dict(orig_data)
        bad1["proof_hash"] = ("0" if orig_data["proof_hash"][0] != "0" else "1") + orig_data["proof_hash"][1:]
        proof_p.write_text(json.dumps(bad1), encoding="utf-8")
        self.assertFalse(validate_proof_artifact(sf, im, lock_p, proof_p).valid)

        # Attack 2: Delete proof_hash field completely
        bad2 = {k: v for k, v in orig_data.items() if k != "proof_hash"}
        proof_p.write_text(json.dumps(bad2), encoding="utf-8")
        self.assertFalse(validate_proof_artifact(sf, im, lock_p, proof_p).valid)

        # Attack 3: Corrupt lockfile status from Approved -> Pending
        proof_p.write_text(json.dumps(orig_data), encoding="utf-8")
        lock_data = json.loads(lock_p.read_text(encoding="utf-8"))
        lock_data["functions"]["f"]["status"] = "Pending"
        lock_p.write_text(json.dumps(lock_data), encoding="utf-8")
        self.assertFalse(validate_proof_artifact(sf, im, lock_p, proof_p).valid)

        # Attack 4: Empty impl file against valid proof
        lock_data["functions"]["f"]["status"] = "Approved"
        lock_p.write_text(json.dumps(lock_data), encoding="utf-8")
        empty_im = parse_impl("")
        self.assertFalse(validate_proof_artifact(sf, empty_im, lock_p, proof_p).valid)


if __name__ == "__main__":
    unittest.main()
