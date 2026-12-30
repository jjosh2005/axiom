"""Axiom v0.3 tests: Ed25519 signed approvals, m-of-n threshold governance,
transactional refinement-gated approvals, structured 5-dimension RefinementResult,
and honest SolverVerified vs. Carcara ProofChecked manifests.
"""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from axiom.governance import (
    GovernanceError,
    generate_ed25519_keypair,
    load_key_registry,
    registry_canonical_hash,
    revoke_key,
)
from axiom.parser import parse_impl, parse_spec
from axiom.proof_checker import certify_verify_results, resolve_carcara_binary
from axiom.sis import (
    approve_spec_file,
    check_refinement,
    check_spec_approval,
    validate_proof_artifact,
    write_proof_artifact,
)
from axiom.vcgen import VerifyStatus, verify_function
from axiom.vir import check_spec_file, lower_to_vir


class TestAxiomV03GovernanceAndProofs(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp_obj = tempfile.TemporaryDirectory(prefix="axiom_v03_")
        self.tmp = Path(self._tmp_obj.name)

    def tearDown(self) -> None:
        self._tmp_obj.cleanup()

    def test_01_ed25519_signed_approval_and_forgery_resistance(self) -> None:
        spec = parse_spec(
            """
            spec fn inc(x: i64) -> i64
                version "1.0"
                requires { x < i64::MAX }
                ensures { result == x + 1 }
            """
        )
        alice_key = self.tmp / "alice.ed25519.key"
        rogue_key = self.tmp / "rogue.ed25519.key"
        keys_reg = self.tmp / ".sis.keys.json"
        lock_p = self.tmp / "inc.sis.lock"

        generate_ed25519_keypair("alice", alice_key, registry_path=keys_reg, min_approvals=1)
        generate_ed25519_keypair("rogue", rogue_key)  # NOT registered in .sis.keys.json

        # 1. Unsigned dev lockfile is REJECTED when .sis.keys.json is enforced
        approve_spec_file(spec, lock_p, approver="alice")
        res_unsigned = check_spec_approval(spec, lock_p, keys_path=keys_reg)
        self.assertFalse(res_unsigned.approved)
        self.assertFalse(res_unsigned.authenticated)

        # 2. Rogue key claiming key_id="alice" is REJECTED
        approve_spec_file(
            spec, lock_p, approver="alice", key_path=rogue_key, key_id="alice", keys_path=keys_reg
        )
        res_rogue = check_spec_approval(spec, lock_p, keys_path=keys_reg)
        self.assertFalse(res_rogue.approved)
        self.assertFalse(res_rogue.authenticated)

        # 3. Genuine Alice Ed25519 signature is ACCEPTED and authenticated
        approve_spec_file(
            spec, lock_p, approver="alice", key_path=alice_key, key_id="alice", keys_path=keys_reg
        )
        res_ok = check_spec_approval(spec, lock_p, keys_path=keys_reg)
        self.assertTrue(res_ok.approved, res_ok.errors)
        self.assertTrue(res_ok.authenticated)

        # 4. Tampering 1 bit of signature hex -> REJECTED
        data = json.loads(lock_p.read_text(encoding="utf-8"))
        sig = data["functions"]["inc"]["signatures"][0]["signature_hex"]
        flipped = ("0" if sig[0] != "0" else "1") + sig[1:]
        data["functions"]["inc"]["signatures"][0]["signature_hex"] = flipped
        lock_p.write_text(json.dumps(data, indent=2), encoding="utf-8")
        self.assertFalse(check_spec_approval(spec, lock_p, keys_path=keys_reg).approved)

        # 5. Tampering version or breaking_change flag breaks signature -> REJECTED
        approve_spec_file(
            spec, lock_p, approver="alice", key_path=alice_key, key_id="alice", keys_path=keys_reg
        )
        data = json.loads(lock_p.read_text(encoding="utf-8"))
        data["functions"]["inc"]["breaking_change"] = True
        lock_p.write_text(json.dumps(data, indent=2), encoding="utf-8")
        self.assertFalse(check_spec_approval(spec, lock_p, keys_path=keys_reg).approved)

    def test_02_threshold_2_of_2_cosigning_and_duplicate_replay_rejection(self) -> None:
        spec = parse_spec(
            """
            spec fn clamp_nonneg(x: i64) -> i64
                version "1.0"
                ensures { result >= 0 }
            """
        )
        alice_key = self.tmp / "alice.key"
        bob_key = self.tmp / "bob.key"
        keys_reg = self.tmp / "team.sis.keys.json"
        lock_p = self.tmp / "clamp.sis.lock"

        generate_ed25519_keypair("alice", alice_key, registry_path=keys_reg, min_approvals=2)
        generate_ed25519_keypair("bob", bob_key, registry_path=keys_reg, min_approvals=2)

        # 1 signature from Alice is insufficient for 2-of-2
        approve_spec_file(spec, lock_p, key_path=alice_key, key_id="alice", keys_path=keys_reg)
        self.assertFalse(check_spec_approval(spec, lock_p, keys_path=keys_reg).approved)

        # Attack: duplicate Alice's valid signature twice -> STILL REJECTED (distinct signers required!)
        data = json.loads(lock_p.read_text(encoding="utf-8"))
        alice_sig = data["functions"]["clamp_nonneg"]["signatures"][0]
        data["functions"]["clamp_nonneg"]["signatures"] = [alice_sig, dict(alice_sig)]
        lock_p.write_text(json.dumps(data, indent=2), encoding="utf-8")
        self.assertFalse(check_spec_approval(spec, lock_p, keys_path=keys_reg).approved)

        # Genuine co-sign by Bob -> ACCEPTED (2 distinct valid signatures)
        approve_spec_file(spec, lock_p, key_path=alice_key, key_id="alice", keys_path=keys_reg)
        approve_spec_file(
            spec, lock_p, key_path=bob_key, key_id="bob", keys_path=keys_reg, co_sign=True
        )
        res = check_spec_approval(spec, lock_p, keys_path=keys_reg)
        self.assertTrue(res.approved, res.errors)
        self.assertTrue(res.authenticated)

    def test_03_transactional_refinement_gated_approval(self) -> None:
        old_spec = parse_spec(
            """
            spec fn abs_val(x: i64) -> i64
                version "1.0"
                requires { x > i64::MIN }
                ensures { result >= 0 && (x >= 0 => result == x) && (x < 0 => result == -x) }
            """
        )
        weakened_spec = parse_spec(
            """
            spec fn abs_val(x: i64) -> i64
                version "1.1"
                requires { x > i64::MIN }
                ensures { result >= 0 }
            """
        )
        strengthened_spec = parse_spec(
            """
            spec fn abs_val(y: i64) -> i64
                version "1.1"
                requires { y > i64::MIN }
                ensures { result >= 0 && (y >= 0 => result == y) && (y < 0 => result == -y) }
            """
        )
        alice_key = self.tmp / "alice.key"
        keys_reg = self.tmp / ".sis.keys.json"
        lock_p = self.tmp / "abs.sis.lock"
        generate_ed25519_keypair("alice", alice_key, registry_path=keys_reg)

        # Weakened replacement blocked automatically by transactional refinement gate
        with self.assertRaises(GovernanceError):
            approve_spec_file(
                weakened_spec,
                lock_p,
                key_path=alice_key,
                key_id="alice",
                prev_spec=old_spec,
            )

        # Valid refinement succeeds automatically
        approve_spec_file(
            strengthened_spec,
            lock_p,
            key_path=alice_key,
            key_id="alice",
            keys_path=keys_reg,
            prev_spec=old_spec,
        )
        self.assertTrue(check_spec_approval(strengthened_spec, lock_p, keys_path=keys_reg).approved)

        # Explicit allow_breaking=True succeeds and binds breaking_change=True into Ed25519 signature
        lock_data = approve_spec_file(
            weakened_spec,
            lock_p,
            key_path=alice_key,
            key_id="alice",
            keys_path=keys_reg,
            prev_spec=old_spec,
            allow_breaking=True,
        )
        self.assertTrue(lock_data["functions"]["abs_val"]["breaking_change"])
        self.assertTrue(check_spec_approval(weakened_spec, lock_p, keys_path=keys_reg).approved)

    def test_04_structured_5_dimension_refinement_aggregation(self) -> None:
        old_s = parse_spec(
            """
            spec fn f(mut x: i64) -> i64
                needs { Clock }
                modifies { x }
                requires { x >= 0 }
                ensures { result == x }
            """
        ).functions[0]
        new_ok = parse_spec(
            """
            spec fn f(mut y: i64) -> i64
                needs { Clock }
                modifies { y }
                requires { true }
                ensures { (y >= 0 => result == y) && (y < 0 => result == 0) }
            """
        ).functions[0]
        new_eff_bad = parse_spec(
            """
            spec fn f(mut x: i64) -> i64
                needs { Clock, Network }
                modifies { x }
                requires { x >= 0 }
                ensures { result == x }
            """
        ).functions[0]

        # Valid refinement: all 5 dimensions VERIFIED
        r_ok = check_refinement(old_s, new_ok)
        self.assertTrue(r_ok.is_refinement)
        self.assertEqual(r_ok.status, VerifyStatus.VERIFIED)
        self.assertEqual(r_ok.signature_status, VerifyStatus.VERIFIED)
        self.assertEqual(r_ok.precondition_status, VerifyStatus.VERIFIED)
        self.assertEqual(r_ok.postcondition_status, VerifyStatus.VERIFIED)
        self.assertEqual(r_ok.effects_status, VerifyStatus.VERIFIED)
        self.assertEqual(r_ok.frame_status, VerifyStatus.VERIFIED)

        # Solver Unknown with valid sig/eff/frame -> overall UNKNOWN
        r_unk = check_refinement(old_s, new_ok, force_unknown=True)
        self.assertFalse(r_unk.is_refinement)
        self.assertEqual(r_unk.status, VerifyStatus.UNKNOWN)
        self.assertEqual(r_unk.precondition_status, VerifyStatus.UNKNOWN)
        self.assertEqual(r_unk.postcondition_status, VerifyStatus.UNKNOWN)
        self.assertEqual(r_unk.effects_status, VerifyStatus.VERIFIED)

        # Expanded effects + solver Unknown -> REFUTED dominates UNKNOWN!
        r_ref = check_refinement(old_s, new_eff_bad, force_unknown=True)
        self.assertFalse(r_ref.is_refinement)
        self.assertEqual(r_ref.status, VerifyStatus.REFUTED)
        self.assertEqual(r_ref.effects_status, VerifyStatus.REFUTED)
        self.assertEqual(r_ref.precondition_status, VerifyStatus.UNKNOWN)

    def test_05_honest_solver_verified_vs_carcara_proof_checked(self) -> None:
        spec = parse_spec(
            """
            spec fn inc(x: i64) -> i64
                version "1.0"
                requires { x < i64::MAX }
                ensures { result == x + 1 }
            """
        )
        impl = parse_impl("fn inc(x: i64) -> i64 { return x + 1; }")
        alice_key = self.tmp / "alice.key"
        keys_reg = self.tmp / ".sis.keys.json"
        lock_p = self.tmp / "inc.sis.lock"
        proof_p = self.tmp / "inc.proof.json"

        generate_ed25519_keypair("alice", alice_key, registry_path=keys_reg)
        approve_spec_file(spec, lock_p, key_path=alice_key, key_id="alice", keys_path=keys_reg)
        approval = check_spec_approval(spec, lock_p, keys_path=keys_reg)
        self.assertTrue(approval.authenticated)

        vr = verify_function(lower_to_vir(spec, impl)[0], check_spec_file(spec))
        self.assertEqual(vr.status, VerifyStatus.VERIFIED)

        # Without Carcara certification -> honestly labeled SolverVerified + explicit assumption
        m_solver = write_proof_artifact(
            spec,
            impl,
            [vr],
            proof_p,
            authenticated_approval=approval.authenticated,
        )
        self.assertEqual(m_solver["overall_status"], "SolverVerified")
        self.assertFalse(m_solver["proof_checked"])
        self.assertIn("smt_solver_unverified_proof", m_solver["trusted_assumptions"])
        self.assertNotIn("governance:unsigned_approval", m_solver["trusted_assumptions"])

        # Standard validation accepts SolverVerified, but require_proof_checked=True REJECTS it
        val_std = validate_proof_artifact(spec, impl, lock_p, proof_p, keys_path=keys_reg)
        self.assertTrue(val_std.valid)
        self.assertTrue(val_std.authenticated_approval)
        self.assertFalse(val_std.proof_checked)

        val_strict = validate_proof_artifact(
            spec, impl, lock_p, proof_p, keys_path=keys_reg, require_proof_checked=True
        )
        self.assertFalse(val_strict.valid)

        # If Carcara binary is installed on this host (e.g. Linux CI), verify REAL ProofChecked!
        if resolve_carcara_binary() is not None:
            cert = certify_verify_results([vr])
            self.assertTrue(cert.proof_checked, cert.errors)
            m_checked = write_proof_artifact(
                spec,
                impl,
                [vr],
                proof_p,
                certification=cert,
                authenticated_approval=approval.authenticated,
            )
            self.assertEqual(m_checked["overall_status"], "ProofChecked")
            self.assertTrue(m_checked["proof_checked"])
            self.assertNotIn("smt_solver_unverified_proof", m_checked["trusted_assumptions"])
            val_checked = validate_proof_artifact(
                spec, impl, lock_p, proof_p, keys_path=keys_reg, require_proof_checked=True
            )
            self.assertTrue(val_checked.valid, val_checked.errors)
            self.assertTrue(val_checked.proof_checked)

    def test_06_key_revocation_cross_project_replay_and_registry_tampering(self) -> None:
        spec = parse_spec(
            """
            spec fn inc(x: i64) -> i64
                version "1.0"
                requires { x < i64::MAX }
                ensures { result == x + 1 }
            """
        )
        alice_key = self.tmp / "alice.key"
        reg_a = self.tmp / "repo_a.keys.json"
        reg_b = self.tmp / "repo_b.keys.json"
        lock_a = self.tmp / "repo_a.sis.lock"

        # Register Alice in repo-a and repo-b with DIFFERENT project_id
        _, alice_pub = generate_ed25519_keypair(
            "alice", alice_key, registry_path=reg_a, project_id="org/repo-a", policy_version=1
        )
        reg_b.write_text(
            json.dumps(
                {
                    "format_version": "0.3",
                    "project_id": "org/repo-b",
                    "policy_version": 1,
                    "min_approvals": 1,
                    "authorized_keys": [{"key_id": "alice", "public_key_hex": alice_pub, "role": "spec-owner"}],
                    "revoked_keys": [],
                },
                indent=2,
            ),
            encoding="utf-8",
        )
        reg_a_hash = registry_canonical_hash(load_key_registry(reg_a))

        approve_spec_file(
            spec,
            lock_a,
            key_path=alice_key,
            key_id="alice",
            project_id="org/repo-a",
            policy_version=1,
            registry_hash=reg_a_hash,
        )
        # Valid against repo-a with expected trust root hash
        res_ok = check_spec_approval(
            spec, lock_a, keys_path=reg_a, expected_registry_hash=reg_a_hash
        )
        self.assertTrue(res_ok.approved, res_ok.errors)

        # Attack 1: Cross-project replay (repo-a lockfile presented to repo-b) -> REJECTED!
        res_replay = check_spec_approval(spec, lock_a, keys_path=reg_b)
        self.assertFalse(res_replay.approved)

        # Attack 2: Registry hash mismatch (e.g. attacker tampered registry) -> REJECTED!
        res_bad_root = check_spec_approval(
            spec, lock_a, keys_path=reg_a, expected_registry_hash="0" * 64
        )
        self.assertFalse(res_bad_root.approved)

        # Attack 3: Key revocation immediately invalidates Alice's previously valid signature!
        revoke_key(reg_a, key_id="alice", bump_policy_version=False)
        res_revoked = check_spec_approval(spec, lock_a, keys_path=reg_a)
        self.assertFalse(res_revoked.approved)

    def test_07_mandatory_registry_hash_and_external_trust_root_pinning(self) -> None:
        from axiom.cli import main as cli_main

        spec_p = self.tmp / "inc.spec.ax"
        impl_p = self.tmp / "inc.impl.ax"
        spec_p.write_text(
            'spec fn inc(x: i64) -> i64 version "1.0" requires { x < i64::MAX } ensures { result == x + 1 }\n',
            encoding="utf-8",
        )
        impl_p.write_text("fn inc(x: i64) -> i64 { return x + 1; }\n", encoding="utf-8")
        spec = parse_spec(spec_p.read_text(encoding="utf-8"))

        alice_key = self.tmp / "alice.key"
        rogue_key = self.tmp / "rogue.key"
        keys_reg = self.tmp / ".sis.keys.json"
        rogue_reg = self.tmp / "rogue.keys.json"
        lock_p = self.tmp / "inc.sis.lock"
        proof_p = self.tmp / "inc.proof.json"

        generate_ed25519_keypair("alice", alice_key, registry_path=keys_reg, min_approvals=1)
        pinned_hash = registry_canonical_hash(load_key_registry(keys_reg))

        # 1. Missing registry_hash (omitted when signing without keys_path) -> REJECTED in signed mode!
        approve_spec_file(spec, lock_p, key_path=alice_key, key_id="alice")
        res_empty = check_spec_approval(spec, lock_p, keys_path=keys_reg)
        self.assertFalse(res_empty.approved)
        self.assertTrue(any("registry_hash" in e for e in res_empty.errors))

        # 2. Explicitly deleting registry_hash key from lockfile -> REJECTED!
        data = json.loads(lock_p.read_text(encoding="utf-8"))
        del data["registry_hash"]
        lock_p.write_text(json.dumps(data, indent=2), encoding="utf-8")
        res_missing = check_spec_approval(spec, lock_p, keys_path=keys_reg)
        self.assertFalse(res_missing.approved)
        self.assertTrue(any("registry_hash" in e for e in res_missing.errors))

        # 3. Valid signed lockfile bound to keys_reg -> ACCEPTED with matching pinned_hash
        approve_spec_file(spec, lock_p, key_path=alice_key, key_id="alice", keys_path=keys_reg)
        res_ok = check_spec_approval(
            spec, lock_p, keys_path=keys_reg, expected_registry_hash=pinned_hash
        )
        self.assertTrue(res_ok.approved, res_ok.errors)
        self.assertTrue(res_ok.authenticated)

        # 4. expected_registry_hash without keys_path -> FAIL CLOSED!
        res_no_keys = check_spec_approval(spec, lock_p, expected_registry_hash=pinned_hash)
        self.assertFalse(res_no_keys.approved)

        # 5. Stale registry_hash: attacker adds rogue key to keys_reg (even keeping Alice) -> REJECTED!
        generate_ed25519_keypair("rogue", rogue_key, registry_path=keys_reg, min_approvals=1)
        res_stale = check_spec_approval(spec, lock_p, keys_path=keys_reg)
        self.assertFalse(res_stale.approved)
        self.assertTrue(any("registry_hash" in e for e in res_stale.errors))

        # 6. Substituted registry + re-signed rogue lockfile -> REJECTED by externally pinned hash!
        generate_ed25519_keypair("rogue", rogue_key, registry_path=rogue_reg, min_approvals=1)
        rogue_lock = self.tmp / "rogue.sis.lock"
        approve_spec_file(spec, rogue_lock, key_path=rogue_key, key_id="rogue", keys_path=rogue_reg)
        res_sub = check_spec_approval(
            spec, rogue_lock, keys_path=rogue_reg, expected_registry_hash=pinned_hash
        )
        self.assertFalse(res_sub.approved)
        self.assertTrue(any("registry hash mismatch" in e for e in res_sub.errors))

        # 7. CLI verify & check-proof expose --expected-registry-hash and fail closed on mismatch
        clean_reg = self.tmp / "clean.keys.json"
        generate_ed25519_keypair("alice", alice_key, registry_path=clean_reg, min_approvals=1)
        clean_hash = registry_canonical_hash(load_key_registry(clean_reg))
        self.assertEqual(
            cli_main(
                [
                    "approve",
                    str(spec_p),
                    "--lock",
                    str(lock_p),
                    "--key",
                    str(alice_key),
                    "--key-id",
                    "alice",
                    "--keys",
                    str(clean_reg),
                ]
            ),
            0,
        )
        self.assertEqual(
            cli_main(
                [
                    "verify",
                    str(spec_p),
                    str(impl_p),
                    "--lock",
                    str(lock_p),
                    "--keys",
                    str(clean_reg),
                    "--expected-registry-hash",
                    clean_hash,
                    "--proof",
                    str(proof_p),
                ]
            ),
            0,
        )
        self.assertEqual(
            cli_main(
                [
                    "check-proof",
                    str(spec_p),
                    str(impl_p),
                    "--lock",
                    str(lock_p),
                    "--proof",
                    str(proof_p),
                    "--keys",
                    str(clean_reg),
                    "--expected-registry-hash",
                    clean_hash,
                ]
            ),
            0,
        )
        # Wrong expected hash rejected on both verify and check-proof
        self.assertNotEqual(
            cli_main(
                [
                    "verify",
                    str(spec_p),
                    str(impl_p),
                    "--lock",
                    str(lock_p),
                    "--keys",
                    str(clean_reg),
                    "--expected-registry-hash",
                    "f" * 64,
                ]
            ),
            0,
        )
        self.assertNotEqual(
            cli_main(
                [
                    "check-proof",
                    str(spec_p),
                    str(impl_p),
                    "--lock",
                    str(lock_p),
                    "--proof",
                    str(proof_p),
                    "--keys",
                    str(clean_reg),
                    "--expected-registry-hash",
                    "f" * 64,
                ]
            ),
            0,
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
