# Axiom Threat Model & Trusted Computing Base (v0.3)

> **Notice:** This document defines Axiom's security boundaries, trust roots, explicit Trusted Computing Base (TCB), and out-of-scope threats. Automated CI security scans (`bandit`, `pip-audit`, `ruff`, `blood lint`, `shellcheck`, `actionlint`) and adversarial test suites are necessary hygiene, **not** a substitute for an independent cryptographic or formal-methods audit.

---

## 1. Protected Assets

1. **Approved Behavioral Specifications (`.spec.ax`)** — Authoritative contracts (`requires`, `ensures`, `needs`, `modifies`) that implementations must satisfy.
2. **Governance Policy & Trust Root (`.sis.keys.json` & `axiom.json`)** — Authorized reviewer Ed25519 public keys, `min_approvals` threshold, `project_id`, `policy_version`, `revoked_keys`, and verification knobs.
3. **Signed Approval Lockfiles (`.sis.lock`)** — Cryptographic binding of specification Merkle hashes, config hash, project/policy context, and reviewer Ed25519 signatures.
4. **Proof Artifacts (`.proof.json`)** — Provenance manifests linking exact spec/impl/config/VC hashes to solver outcomes (`SolverVerified`) or Carcara-checked Alethe certificates (`ProofChecked`).
5. **Verified Executables** — Native binaries produced by `blood axiom build` subject to documented backend trust boundaries.

---

## 2. Explicit Trusted Computing Base (TCB)

To avoid collapsing distinct assurances into a single vague "formally verified" claim, Axiom separates four guarantees and their exact TCBs:

| Guarantee | What Is Established | Components in the TCB |
|---|---|---|
| **(a) Solver Result (`SolverVerified`)** | Z3 (and optionally `cvc5`) returned `unsat` on each generated VC. | Parser, VIR type/effect/call-graph checker, VC generator, flat SMT-LIB2 encoder, Z3 / `cvc5` solver. |
| **(b) Independent Proof Check (`ProofChecked`)** | Carcara 1.2.0 checked a hole-free Alethe proof certificate for every VC (`valid`, not `holey`/`invalid`). | Parser, VIR, VC generator, flat SMT-LIB2 encoder, Carcara 1.2.0, audited `axiom_core.rare` rewrite axioms (removes Z3 and `cvc5` from the proof-checking TCB). |
| **(c) Artifact & Governance Binding** | Spec/impl/config have not drifted since approval and verification; approvals carry $\ge m$ distinct non-revoked Ed25519 signatures from `.sis.keys.json`. | Canonical AST Merkle hasher, SHA-256, RFC 8032 Ed25519 implementation (`std.crypto.ed25519` / `cryptography`), **and out-of-band integrity of the `.sis.keys.json` trust root**. |
| **(d) Native Execution (`blood axiom build`)** | Compiled binary reflects the verified Typed VIR. | All of the above **plus** Axiom Blood codegen, Blood compiler (`anomalyco/blood` pinned commit `5ce8e6972c17a5113bc293486fed8177785ccb75`), LLVM/Clang backend (`llvm_backend_unverified`), OS kernel, and contracted `std.sys.*` runtime wrappers (`stdlib_trust_boundary:*`). |

---

## 3. Key Registry Trust Root & Operational Governance

Ed25519 signature verification is only as strong as the trust root that defines which public keys and threshold are valid.

### Bootstrapping & Pinning the Trust Root
- Generate each reviewer's Ed25519 keypair offline (`keygen`) and store private seeds outside Git (mode `0600`).
- Commit `.sis.keys.json` under strict repository branch protection requiring independent code-owner review (separate from implementation authors).
- Pin the canonical SHA-256 fingerprint (`registry_canonical_hash`, printed by `keygen` and `revoke-key`) in protected CI configuration (`--expected-registry-hash` or `AXIOM_EXPECTED_REGISTRY_HASH`) or `axiom.json` (`pinned_registry_hash`), so an attacker with write access to a feature branch cannot silently substitute `.sis.keys.json`, lower `min_approvals`, or inject a rogue key.
- Signed approval verification **fails closed** if `registry_hash` is missing, empty, or stale in `.sis.lock`, or if an external trust-root hash is specified without `--keys`.

### Anti-Replay & Trust-Root Context Binding
Every Ed25519 signature signs the domain-separated payload (enforced byte-for-byte across Python and native Blood by `conformance/check_parity.py`):
```text
axiom-sis-v0.3|proj=<project_id>|pol=<policy_version>|reg=<registry_hash>|fn=<name>|ver=<version>|spec=<spec_merkle_hash>|cfg=<config_hash>|key=<key_id>|breaking=<true|false>
```
This binds every signature to:
- Repository/project identity (`project_id`) — blocks cross-project replay.
- Governance epoch (`policy_version`) — blocks replay across policy rotations.
- Key-registry fingerprint (`registry_hash`) — cryptographically binds approvals to the exact trusted key set, roles, revocations, and `min_approvals` threshold.
- Function name, version, canonical spec Merkle hash, config hash, signer `key_id`, and `breaking_change` flag.

### Key Addition, Revocation, Rotation & Compromise Recovery
1. **Adding a reviewer:** Register the new public key via `keygen --keys .sis.keys.json` (or `register_public_key`) in a governance-reviewed PR and update the pinned `registry_hash`.
2. **Revoking a compromised or departing reviewer:** Run `axiom revoke-key --id <key_id> --keys .sis.keys.json --bump-policy`.
   - Adding `key_id` to `revoked_keys` **immediately invalidates** all existing signatures from that key.
   - Bumping `policy_version` invalidates all prior lockfiles across the project, requiring fresh co-signatures from remaining authorized reviewers.
3. **Threshold changes:** Changing `min_approvals` changes `registry_canonical_hash`, invalidating any `.sis.lock` bound to the old `registry_hash`.

---

## 4. Attack Surfaces, Mitigations & Out-of-Scope Threats

| Threat / Attacker | Attack Vector | Current Mitigation | Residual Risk / Status |
|---|---|---|---|
| **Malicious / AI implementation author** | Silently weakens `.spec.ax` postconditions or adds `ensures` to `.impl.ax` | Separate `.spec.ax`/`.impl.ax`; VIR bans impl `ensures`; transactional `approve --prev-spec` runs 5-dim refinement; Ed25519 signature required against `.sis.keys.json` | Requires protected `.sis.keys.json` trust root |
| **Config downgrade attacker** | Flips `check_overflow: false` or `check_consistency: false` in `axiom.json` | `config_hash` bound into `.sis.lock`, Ed25519 payload, and `.proof.json`; disabled checks recorded in `trusted_assumptions` | Mitigated when `config_hash` + signatures enforced |
| **Circular / vacuous proof attack** | Infinite recursion (`f -> f`) or calling unimplemented spec functions | VIR performs 3-color DFS cycle rejection and fails closed on any unimplemented non-stdlib callee | Mitigated for current non-recursive subset |
| **Replay / threshold bypass** | Replays a signature from Repo A to Repo B, duplicates 1 signer twice for 2-of-2, or uses a revoked key | `project_id`, `policy_version`, distinct-signer `Set`, `revoked_keys`, and `registry_hash` checks | Tested in `test_governance_v03.py` and `axiom_tests.blood` |
| **Buggy / malicious SMT solver** | Solver falsely reports `unsat` on a bad VC | Dual-solver Z3 vs. `cvc5` differential suite + hole-free Carcara 1.2.0 `ProofChecked` checking | Mitigated when `--certify` + `--require-proof-checked` used |
| **Adversarial parser / SMT inputs** | Deep nesting DoS, out-of-range literals, SMT-LIB2 keyword parameter names | Explicit depth caps, checked `i64` parsing, `ax_v_<name>` SMT namespacing, Hypothesis + Blood `--fuzz` | Tested continuously in CI |
| **Symbolic variable collision & malformed VIR** | User names a parameter or local `__call_g_1`, `ax_sym_1`, or `ax_call_1`, or corrupted VIR violates type/scope invariants | Independent Typed VIR resolves all variables to integer `SymbolId`s; fail-closed `validate_vir` runs at lowering, VC gen, and codegen; VC gen uses disjoint namespaces (`ax_sym_<id>` vs. `ax_call_<n>`), mechanized in `formal/AxiomCore.lean` (`smt_ident_disjoint`, `function_vc_soundness`) | Mitigated in both Python & Blood; negative IR-corruption & collision tests enforced in CI |
| **Python vs. Blood vs. Lean semantic divergence** | One implementation accepts an invalid program, drops a VIR constructor, or computes a different hash/signature | Mandatory CI gates: 3-way VIR constructor drift gate (`conformance/check_vir_matrix.py`), structured-stage parity corpus (`conformance/corpus.json` + `conformance/check_parity.py`), and multi-program VIR-to-native translation validation (`conformance/translation_validate.py`) | Enforced on every push/PR |
| **Compromised build host / LLVM / OS** | Backdoored `clang`, LLVM miscompilation, compromised runner | Pinned Blood commit SHA, SHA-pinned GitHub Actions, pinned `requirements-ci.txt`, Carcara SHA-256 verification; `"llvm_backend_unverified"` recorded explicitly | **Out of scope** for v0.3 (requires verified lowering & reproducible/isolated build infra) |
| **Compromised reviewer private keys (all $m$ keys)** | Attacker steals $\ge m$ authorized Ed25519 seeds | `m-of-n` threshold governance + revocation (`revoke-key --bump-policy`) | **Out of scope** once quorum is compromised |
| **Inadequate initial requirements** | Reviewers sign a consistent but under-specified contract | Distinction between consistency, refinement, and adequacy documented explicitly | **Out of scope** for automated theorem proving; requires human/model review |
