"""Shared conformance corpus verification for the Python reference implementation.

Reads `conformance/corpus.json` and verifies all 7 semantic parity categories:
parser, VIR, VC verification, 5-dimension refinement, consistency, byte-identical
canonical AST Merkle hashes, and RFC 8032 Ed25519 governance signatures.
"""

from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path
from typing import Any, ClassVar

REPO_ROOT = Path(__file__).resolve().parents[2]
CORPUS_PATH = REPO_ROOT / "conformance" / "corpus.json"
sys.path.insert(0, str(REPO_ROOT / "prototype-py" / "src"))

from axiom.governance import (
    AuthorizedKey,
    KeyRegistry,
    registry_canonical_hash,
    sign_approval_entry,
    verify_approval_signature,
)
from axiom.parser import ParseError, parse_impl, parse_spec
from axiom.sis import (
    ConsistencyStatus,
    check_refinement,
    check_spec_consistency,
    impl_canonical_hash,
    spec_merkle_hash,
)
from axiom.vcgen import VerifyStatus, verify_function
from axiom.vir import TypeCheckError, check_spec_file, lower_to_vir


class TestSharedConformanceCorpus(unittest.TestCase):
    corpus: ClassVar[dict[str, Any]] = {}

    @classmethod
    def setUpClass(cls) -> None:
        cls.corpus = json.loads(CORPUS_PATH.read_text(encoding="utf-8"))

    def test_01_parser_conformance(self) -> None:
        for case in self.corpus["parser"]:
            with self.subTest(id=case["id"]):
                fn = parse_spec if case["kind"] == "spec" else parse_impl
                if case["expect_ok"]:
                    fn(case["source"])
                else:
                    with self.assertRaises(ParseError):
                        fn(case["source"])

    def test_02_vir_conformance(self) -> None:
        for case in self.corpus["vir"]:
            with self.subTest(id=case["id"]):
                sf = parse_spec(case["spec"])
                im = parse_impl(case["impl"])
                if case["expect_ok"]:
                    lower_to_vir(sf, im)
                else:
                    with self.assertRaises(TypeCheckError):
                        lower_to_vir(sf, im)

    def test_03_verify_conformance(self) -> None:
        for case in self.corpus["verify"]:
            with self.subTest(id=case["id"]):
                sf = parse_spec(case["spec"])
                im = parse_impl(case["impl"])
                all_specs = check_spec_file(sf)
                vir_fns = lower_to_vir(sf, im)
                statuses = [verify_function(f, all_specs).status for f in vir_fns]
                if case["expect_status"] == "Verified":
                    self.assertTrue(all(s == VerifyStatus.VERIFIED for s in statuses), statuses)
                else:
                    self.assertTrue(any(s == VerifyStatus.REFUTED for s in statuses), statuses)

    def test_04_refinement_conformance(self) -> None:
        for case in self.corpus["refinement"]:
            with self.subTest(id=case["id"]):
                old_fn = parse_spec(case["old_spec"]).functions[0]
                new_fn = parse_spec(case["new_spec"]).functions[0]
                res = check_refinement(old_fn, new_fn)
                self.assertEqual(res.is_refinement, case["expect_refinement"], res.reasons)

    def test_05_consistency_conformance(self) -> None:
        for case in self.corpus["consistency"]:
            with self.subTest(id=case["id"]):
                fn = parse_spec(case["spec"]).functions[0]
                res = check_spec_consistency(fn)
                self.assertEqual(
                    res.status == ConsistencyStatus.CONSISTENT,
                    case["expect_consistent"],
                    res.reason,
                )

    def test_06_canonical_hashes_and_rfc8032_ed25519_parity(self) -> None:
        vec = self.corpus["canonical_hashes_and_ed25519"]
        sp_a = parse_spec(vec["spec_a"]).functions[0]
        sp_b = parse_spec(vec["spec_a_alpha_renamed"]).functions[0]
        sp_m = parse_spec(vec["spec_mutated"]).functions[0]
        im_a = parse_impl(vec["impl_a"]).functions[0]

        h_a = spec_merkle_hash(sp_a, {sp_a.name: sp_a})
        h_b = spec_merkle_hash(sp_b, {sp_b.name: sp_b})
        h_m = spec_merkle_hash(sp_m, {sp_m.name: sp_m})
        ih_a = impl_canonical_hash(im_a)

        self.assertEqual(h_a, vec["expected_spec_merkle_hash"])
        self.assertEqual(h_b, vec["expected_spec_merkle_hash"])
        self.assertNotEqual(h_m, h_a)
        self.assertEqual(ih_a, vec["expected_impl_canonical_hash"])

        reg = KeyRegistry(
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
        reg_h = registry_canonical_hash(reg)
        self.assertEqual(reg_h, vec["expected_registry_canonical_hash"])

        sig = sign_approval_entry(
            vec["rfc8032_seed_hex"],
            fn_name=sp_a.name,
            version=sp_a.version,
            spec_merkle_hash=h_a,
            config_hash=vec["config_hash"],
            key_id=vec["key_id"],
            breaking_change=bool(vec["breaking_change"]),
            project_id=vec["project_id"],
            policy_version=int(vec["policy_version"]),
            registry_hash=reg_h,
        )
        self.assertEqual(sig, vec["expected_ed25519_signature_hex"])
        self.assertTrue(
            verify_approval_signature(
                vec["rfc8032_pub_hex"],
                sig,
                fn_name=sp_a.name,
                version=sp_a.version,
                spec_merkle_hash=h_a,
                config_hash=vec["config_hash"],
                key_id=vec["key_id"],
                breaking_change=bool(vec["breaking_change"]),
                project_id=vec["project_id"],
                policy_version=int(vec["policy_version"]),
                registry_hash=reg_h,
            )
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
