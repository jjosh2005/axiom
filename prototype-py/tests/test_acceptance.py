"""Acceptance test suite covering Axiom v0.2 Section 12.2 / v0.1 Section 23 criteria."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from axiom.parser import parse_impl, parse_spec
from axiom.sis import (
    ConsistencyStatus,
    approve_spec_file,
    check_refinement,
    check_spec_approval,
    check_spec_consistency,
    spec_merkle_hash,
    validate_proof_artifact,
    write_proof_artifact,
)
from axiom.vcgen import VerifyStatus, verify_function
from axiom.vir import TypeCheckError, check_spec_file, lower_to_vir


class TestAxiomAcceptanceCriteria(unittest.TestCase):
    def setUp(self) -> None:
        self.tmpdir = tempfile.TemporaryDirectory()
        self.tmp = Path(self.tmpdir.name)

    def tearDown(self) -> None:
        self.tmpdir.cleanup()

    # 1. Correct implementation satisfies approved contract -> Accept
    def test_01_correct_impl_satisfies_approved_contract(self) -> None:
        spec = parse_spec(
            """
            spec fn increment(x: i64) -> i64
                version "1.0"
                needs { }
                requires { x < i64::MAX }
                ensures { result == x + 1 }
            """
        )
        impl = parse_impl(
            """
            fn increment(x: i64) -> i64
                needs { }
            {
                return x + 1;
            }
            """
        )
        lock_path = self.tmp / "inc.sis.lock"
        proof_path = self.tmp / "inc.proof.json"

        approve_spec_file(spec, lock_path, approver="alice")
        self.assertTrue(check_spec_approval(spec, lock_path).approved)

        all_specs = check_spec_file(spec)
        vir_fns = lower_to_vir(spec, impl)
        res = verify_function(vir_fns[0], all_specs)
        self.assertEqual(res.status, VerifyStatus.VERIFIED)

        write_proof_artifact(spec, impl, [res], proof_path)
        validation = validate_proof_artifact(spec, impl, lock_path, proof_path)
        self.assertTrue(validation.valid, validation.errors)

    # 2. Implementation violates postcondition -> Reject
    def test_02_impl_violates_postcondition_rejected(self) -> None:
        spec = parse_spec(
            """
            spec fn increment(x: i64) -> i64
                requires { x < i64::MAX - 1 }
                ensures { result == x + 1 }
            """
        )
        impl = parse_impl(
            """
            fn increment(x: i64) -> i64 {
                return x + 2;
            }
            """
        )
        all_specs = check_spec_file(spec)
        vir_fns = lower_to_vir(spec, impl)
        res = verify_function(vir_fns[0], all_specs)
        self.assertEqual(res.status, VerifyStatus.REFUTED)
        refuted = [ob for ob in res.obligations if ob.status == VerifyStatus.REFUTED]
        self.assertTrue(len(refuted) >= 1)
        self.assertIsNotNone(refuted[0].counterexample)

    # 3. Implementation requires stronger precondition -> Reject
    def test_03_impl_stronger_precondition_rejected(self) -> None:
        spec = parse_spec(
            """
            spec fn nonneg(x: i64) -> i64
                requires { x >= 0 }
                ensures { result >= 0 }
            """
        )
        impl = parse_impl(
            """
            fn nonneg(x: i64) -> i64
                requires { x > 0 }
            {
                return x;
            }
            """
        )
        all_specs = check_spec_file(spec)
        vir_fns = lower_to_vir(spec, impl)
        res = verify_function(vir_fns[0], all_specs)
        self.assertEqual(res.status, VerifyStatus.REFUTED)
        # Also verify spec-level refinement rejects stronger precondition
        stronger_spec = parse_spec(
            """
            spec fn nonneg(x: i64) -> i64
                requires { x > 0 }
                ensures { result >= 0 }
            """
        )
        ref = check_refinement(spec.functions[0], stronger_spec.functions[0])
        self.assertFalse(ref.is_refinement)
        self.assertEqual(ref.status, VerifyStatus.REFUTED)
        self.assertIn("precondition_strengthened", ref.counterexamples)

    # 4. Postcondition is weakened -> Reject as replacement
    def test_04_weakened_postcondition_rejected(self) -> None:
        old_spec = parse_spec(
            """
            spec fn abs_val(x: i64) -> i64
                requires { x > i64::MIN }
                ensures {
                    result >= 0
                    (x >= 0 => result == x)
                    (x < 0 => result == -x)
                }
            """
        )
        weakened_spec = parse_spec(
            """
            spec fn abs_val(x: i64) -> i64
                requires { x > i64::MIN }
                ensures { result >= 0 }
            """
        )
        ref = check_refinement(old_spec.functions[0], weakened_spec.functions[0])
        self.assertFalse(ref.is_refinement)
        self.assertEqual(ref.status, VerifyStatus.REFUTED)
        self.assertIn("postcondition_weakened", ref.counterexamples)

    # Bonus: Valid conditional refinement (P => P' and (P && Q') => Q) -> Accept
    def test_04b_valid_conditional_refinement_accepted(self) -> None:
        old_spec = parse_spec(
            """
            spec fn clamp_pos(x: i64) -> i64
                requires { x >= 0 }
                ensures { result == x }
            """
        )
        # Weakens precondition to all i64, returns 0 for negative inputs, x for non-negative
        refined_spec = parse_spec(
            """
            spec fn clamp_pos(y: i64) -> i64
                requires { true }
                ensures {
                    (y >= 0 => result == y)
                    (y < 0 => result == 0)
                }
            """
        )
        ref = check_refinement(old_spec.functions[0], refined_spec.functions[0])
        self.assertTrue(ref.is_refinement, ref.reasons)
        self.assertEqual(ref.status, VerifyStatus.VERIFIED)

    # 5. Effect set expanded -> Reject as replacement and reject in VIR
    def test_05_expanded_effects_rejected(self) -> None:
        old_spec = parse_spec(
            """
            spec fn compute(x: i64) -> i64
                needs { Clock }
                requires { x >= 0 }
                ensures { result == x }
            """
        )
        expanded_spec = parse_spec(
            """
            spec fn compute(x: i64) -> i64
                needs { Clock, Network }
                requires { x >= 0 }
                ensures { result == x }
            """
        )
        ref = check_refinement(old_spec.functions[0], expanded_spec.functions[0])
        self.assertFalse(ref.is_refinement)
        self.assertTrue(any("Effect set expanded" in r for r in ref.reasons))

        bad_impl = parse_impl(
            """
            fn compute(x: i64) -> i64
                needs { Clock, Network }
            {
                return x;
            }
            """
        )
        with self.assertRaises(TypeCheckError):
            lower_to_vir(old_spec, bad_impl)

    # 6. Contract is contradictory -> Flagged / Rejected
    def test_06_contradictory_contract_flagged(self) -> None:
        unsat_pre = parse_spec(
            """
            spec fn impossible_pre(x: i64) -> i64
                requires { x > 10 && x < 5 }
                ensures { result == x }
            """
        )
        c1 = check_spec_consistency(unsat_pre.functions[0])
        self.assertEqual(c1.status, ConsistencyStatus.CONTRADICTORY)

        unsat_post = parse_spec(
            """
            spec fn impossible_post(x: i64) -> i64
                requires { x > 0 }
                ensures { result > x && result < x }
            """
        )
        c2 = check_spec_consistency(unsat_post.functions[0])
        self.assertEqual(c2.status, ConsistencyStatus.CONTRADICTORY)

    # 7. Specification changes -> Invalidates affected proofs
    def test_07_spec_change_invalidates_proof(self) -> None:
        spec_v1 = parse_spec(
            """
            spec fn dbl(x: i64) -> i64
                requires { x >= 0 && x <= 1000 }
                ensures { result == x + x }
            """
        )
        impl = parse_impl(
            """
            fn dbl(x: i64) -> i64 {
                return x + x;
            }
            """
        )
        lock_path = self.tmp / "dbl.sis.lock"
        proof_path = self.tmp / "dbl.proof.json"
        approve_spec_file(spec_v1, lock_path)
        res = verify_function(lower_to_vir(spec_v1, impl)[0], check_spec_file(spec_v1))
        write_proof_artifact(spec_v1, impl, [res], proof_path)
        self.assertTrue(validate_proof_artifact(spec_v1, impl, lock_path, proof_path).valid)

        # Modify spec (even if approved again, old proof artifact must be invalidated!)
        spec_v2 = parse_spec(
            """
            spec fn dbl(x: i64) -> i64
                requires { x >= 0 && x <= 2000 }
                ensures { result == x + x }
            """
        )
        approve_spec_file(spec_v2, lock_path)
        val = validate_proof_artifact(spec_v2, impl, lock_path, proof_path)
        self.assertFalse(val.valid)
        self.assertTrue(any("specification has changed" in e for e in val.errors))

    # 8. Implementation changes -> Invalidates & requires recheck
    def test_08_impl_change_invalidates_proof(self) -> None:
        spec = parse_spec(
            """
            spec fn dbl(x: i64) -> i64
                requires { x >= 0 && x <= 1000 }
                ensures { result == x + x }
            """
        )
        impl_v1 = parse_impl(
            """
            fn dbl(x: i64) -> i64 {
                return x + x;
            }
            """
        )
        impl_v2 = parse_impl(
            """
            fn dbl(x: i64) -> i64 {
                return x * 2;
            }
            """
        )
        lock_path = self.tmp / "dbl2.sis.lock"
        proof_path = self.tmp / "dbl2.proof.json"
        approve_spec_file(spec, lock_path)
        res1 = verify_function(lower_to_vir(spec, impl_v1)[0], check_spec_file(spec))
        write_proof_artifact(spec, impl_v1, [res1], proof_path)
        self.assertTrue(validate_proof_artifact(spec, impl_v1, lock_path, proof_path).valid)

        # Changing impl invalidates old proof
        val = validate_proof_artifact(spec, impl_v2, lock_path, proof_path)
        self.assertFalse(val.valid)
        self.assertTrue(any("implementation has changed" in e for e in val.errors))

        # Re-verifying impl_v2 restores valid proof
        res2 = verify_function(lower_to_vir(spec, impl_v2)[0], check_spec_file(spec))
        self.assertEqual(res2.status, VerifyStatus.VERIFIED)
        write_proof_artifact(spec, impl_v2, [res2], proof_path)
        self.assertTrue(validate_proof_artifact(spec, impl_v2, lock_path, proof_path).valid)

    # 9. Spec Merkle hash differs from lockfile -> Require new approval
    #    (and alpha-renaming / comments preserve the Merkle hash!)
    def test_09_spec_hash_mismatch_requires_approval(self) -> None:
        spec_orig = parse_spec(
            """
            spec fn add_pos(a: i64, b: i64) -> i64
                requires { a > 0 && b > 0 && a <= 1000 && b <= 1000 }
                ensures { result == a + b }
            """
        )
        spec_alpha_reformatted = parse_spec(
            """
            // Comment & alpha-renamed params should produce identical Merkle hash
            spec fn add_pos(x: i64, y: i64) -> i64
                requires { x > 0 && y > 0 && x <= 1000 && y <= 1000 }
                ensures { result == x + y }
            """
        )
        spec_modified = parse_spec(
            """
            spec fn add_pos(a: i64, b: i64) -> i64
                requires { a >= 0 && b > 0 && a <= 1000 && b <= 1000 }
                ensures { result == a + b }
            """
        )
        h_orig = spec_merkle_hash(spec_orig.functions[0], check_spec_file(spec_orig))
        h_alpha = spec_merkle_hash(
            spec_alpha_reformatted.functions[0], check_spec_file(spec_alpha_reformatted)
        )
        self.assertEqual(h_orig, h_alpha)

        lock_path = self.tmp / "add.sis.lock"
        approve_spec_file(spec_orig, lock_path)
        self.assertTrue(check_spec_approval(spec_alpha_reformatted, lock_path).approved)

        approval = check_spec_approval(spec_modified, lock_path)
        self.assertFalse(approval.approved)
        self.assertTrue(any("Merkle hash mismatch" in e for e in approval.errors))

    # 10. Unverified or tampered proof artifact -> Reject verified status
    def test_10_unverified_or_tampered_proof_rejected(self) -> None:
        spec = parse_spec(
            """
            spec fn id_val(x: i64) -> i64
                ensures { result == x }
            """
        )
        impl = parse_impl(
            """
            fn id_val(x: i64) -> i64 {
                return x;
            }
            """
        )
        lock_path = self.tmp / "id.sis.lock"
        proof_path = self.tmp / "id.proof.json"
        approve_spec_file(spec, lock_path)
        res = verify_function(lower_to_vir(spec, impl)[0], check_spec_file(spec))
        write_proof_artifact(spec, impl, [res], proof_path)

        # Tamper with the proof artifact
        data = json.loads(proof_path.read_text(encoding="utf-8"))
        data["verification_level"] = "End-to-End"
        proof_path.write_text(json.dumps(data, indent=2), encoding="utf-8")

        val = validate_proof_artifact(spec, impl, lock_path, proof_path)
        self.assertFalse(val.valid)
        self.assertTrue(any("integrity hash mismatch" in e for e in val.errors))

    # 11. Solver returns unknown -> Never claim Verified
    def test_11_solver_unknown_never_claims_verified(self) -> None:
        spec = parse_spec(
            """
            spec fn id_val(x: i64) -> i64
                ensures { result == x }
            """
        )
        impl = parse_impl(
            """
            fn id_val(x: i64) -> i64 {
                return x;
            }
            """
        )
        lock_path = self.tmp / "unk.sis.lock"
        proof_path = self.tmp / "unk.proof.json"
        approve_spec_file(spec, lock_path)

        res = verify_function(
            lower_to_vir(spec, impl)[0], check_spec_file(spec), force_unknown=True
        )
        self.assertEqual(res.status, VerifyStatus.UNKNOWN)

        manifest = write_proof_artifact(spec, impl, [res], proof_path)
        self.assertNotEqual(manifest["overall_status"], "Verified")
        val = validate_proof_artifact(spec, impl, lock_path, proof_path)
        self.assertFalse(val.valid)

    # 12. Regression: truncating negative div/mod and -i64::MIN overflow
    def test_12_truncating_div_mod_and_neg_min_overflow(self) -> None:
        spec_ok = parse_spec(
            """
            spec fn neg_div() -> i64 ensures { result == -3 }
            spec fn neg_mod() -> i64 ensures { result == -1 }
            """
        )
        impl_ok = parse_impl(
            """
            fn neg_div() -> i64 { return -7 / 2; }
            fn neg_mod() -> i64 { return -7 % 2; }
            """
        )
        all_specs = check_spec_file(spec_ok)
        vir = lower_to_vir(spec_ok, impl_ok)
        self.assertEqual(verify_function(vir[0], all_specs).status, VerifyStatus.VERIFIED)
        self.assertEqual(verify_function(vir[1], all_specs).status, VerifyStatus.VERIFIED)

        spec_euclid = parse_spec("spec fn neg_div() -> i64 ensures { result == -4 }")
        impl_one = parse_impl("fn neg_div() -> i64 { return -7 / 2; }")
        self.assertEqual(
            verify_function(lower_to_vir(spec_euclid, impl_one)[0], check_spec_file(spec_euclid)).status,
            VerifyStatus.REFUTED,
        )

        spec_min = parse_spec("spec fn bad_neg() -> i64 ensures { result >= 0 }")
        impl_min = parse_impl("fn bad_neg() -> i64 { return -i64::MIN; }")
        self.assertEqual(
            verify_function(lower_to_vir(spec_min, impl_min)[0], check_spec_file(spec_min)).status,
            VerifyStatus.REFUTED,
        )

    # 13. Regression: short-circuit && guards division safety VCs
    def test_13_short_circuit_guard_division(self) -> None:
        spec = parse_spec(
            """
            spec fn guarded_div_pos(a: i64, b: i64) -> i64
                ensures { result == 0 || result == 1 }
            """
        )
        impl = parse_impl(
            """
            fn guarded_div_pos(a: i64, b: i64) -> i64 {
                if b != 0 && !(a == i64::MIN && b == -1) && a / b > 0 {
                    return 1;
                } else {
                    return 0;
                }
            }
            """
        )
        all_specs = check_spec_file(spec)
        vir = lower_to_vir(spec, impl)
        self.assertEqual(verify_function(vir[0], all_specs).status, VerifyStatus.VERIFIED)

    # 14. Regression: duplicate/result params, impl ensures reject, unguarded order rejected
    def test_14_dup_params_impl_ensures_and_guard_order(self) -> None:
        with self.assertRaises(TypeCheckError):
            check_spec_file(parse_spec("spec fn dup(x: i64, x: i64) -> i64 ensures { result == x }"))
        with self.assertRaises(TypeCheckError):
            check_spec_file(parse_spec("spec fn bad(result: i64) -> i64 ensures { result == 0 }"))

        ok_spec = parse_spec("spec fn inc(x: i64) -> i64 requires { x < i64::MAX } ensures { result == x + 1 }")
        bad_impl = parse_impl("fn inc(x: i64) -> i64 ensures { true } { return x + 1; }")
        with self.assertRaises(TypeCheckError):
            lower_to_vir(ok_spec, bad_impl)

        bad_guard_spec = parse_spec("spec fn bad_guard(x: i64) -> i64 ensures { result == 0 || result == 1 }")
        bad_guard_impl = parse_impl(
            """
            fn bad_guard(x: i64) -> i64 {
                if 10 / x == 0 && x != 0 { return 1; } else { return 0; }
            }
            """
        )
        self.assertEqual(
            verify_function(
                lower_to_vir(bad_guard_spec, bad_guard_impl)[0],
                check_spec_file(bad_guard_spec),
            ).status,
            VerifyStatus.REFUTED,
        )


if __name__ == "__main__":
    unittest.main()
