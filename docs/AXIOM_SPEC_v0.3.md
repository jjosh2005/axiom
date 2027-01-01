# AXIOM v0.3 — Normative Technical Specification

**Status:** Normative for Axiom `v0.3` (`compiler/axiom/` and `prototype-py/`)  
**Supersedes:** [AXIOM_SPEC_v0.2.md](AXIOM_SPEC_v0.2.md) (preserved for historical reference)  
**Pinned Blood Commit:** `5ce8e6972c17a5113bc293486fed8177785ccb75`  
**Security & TCB Companion:** [THREAT_MODEL.md](THREAT_MODEL.md)

---

## 1. Architecture: Four Independent Trust Boundaries

Axiom separates verification and governance into four explicit layers so each claim carries precise, auditable assumptions:

1. **Layer 1 — Specification Governance:** RFC 8032 Ed25519 signed approvals in `.sis.lock`, verified against a separately governed `.sis.keys.json` public-key registry (`project_id`, `policy_version`, `min_approvals`, `authorized_keys`, `revoked_keys`, `registry_canonical_hash`), plus transactional refinement-gated `approve --prev-spec`.
2. **Layer 2 — Specification Integrity System (SIS):** Physical separation of `.spec.ax` and `.impl.ax`, alpha-invariant canonical AST Merkle SHA-256 hashing, hashed `axiom.json` configs (`config_hash`), consistency checking, and 5-dimension behavioral refinement checking.
3. **Layer 3 — Mathematical Verification:** Typed VIR, acyclic call-graph enforcement, path-sensitive checked `i64` VC generation, strict three-valued solver outcomes (`Verified` / `Refuted` / `Unknown`), flat `let`-free SMT-LIB2 2.6 emission, `cvc5` Alethe proof generation, and independent hole-free **Carcara 1.2.0** certificate checking (`ProofChecked` vs. `SolverVerified`).
4. **Layer 4 — Execution Integrity:** Blood's ownership & effect system, contracted `std.sys.*` runtime trust boundaries, and native compilation via Blood's LLVM backend (**explicitly recorded as `llvm_backend_unverified`**).

---

## 2. Implementation Status Matrix

To keep claims strictly aligned with verified code, every language and verification feature is classified below:

| Area / Feature | Status | Notes / Evidence |
|---|---|---|
| Core types (`i64`, `bool`), literals (`i64::MIN..i64::MAX`) | **Implemented** | Blood & Python parsers, independent Typed VIR, VC gen, VIR interpreter |
| Independent Typed VIR (`VirExpr`/`VirStmt`) with compiler-allocated `SymbolId`s & fail-closed `validate_vir` | **Implemented** | Zero AST nodes in `VerifiedFnIR`; disjoint SMT namespaces (`ax_sym_<id>` vs. `ax_call_<n>`); `validate_vir` enforces unique IDs, lexical scope, types, return coverage, and call signatures before VC gen & codegen |
| Control flow (`let`, shadowing, `if`/`else` stmt & expr, empty `else`, `return`, `VirDiscard`) | **Implemented** | Shadowing resolved to unique `SymbolId`s at VIR lowering; path-sensitive VC gen |
| Checked `i64` arithmetic (`+`, `-`, `*`, unary `-`, truncating `/` & `%`, `I64_MIN / -1`, `I64_MIN % -1`) | **Implemented** | Safety VCs checked before result use; verified against VIR interpreter & native Blood |
| Short-circuit boolean operators (`&&`, `||`, `=>`) with RHS safety VC guards | **Implemented** | Guarded RHS VCs in Blood & Python |
| Inter-procedural contract composition (acyclic call graph) | **Implemented** | Callee preconditions checked; callee postconditions assumed; recursion & unimplemented callees rejected fail-closed |
| Separate `.spec.ax` / `.impl.ax` + byte-identical alpha-invariant AST Merkle SHA-256 | **Implemented** | Byte-identical across Blood & Python; verified by `conformance/corpus.json` |
| Hashed `axiom.json` (`config_hash`), `pinned_registry_hash` & `allow_effects` allowlist | **Implemented** | Blood (`config.blood`) + CLI `--expected-registry-hash` / `AXIOM_EXPECTED_REGISTRY_HASH` |
| Ed25519 signed `.sis.lock`, mandatory `registry_hash`, `m-of-n` `.sis.keys.json`, `project_id`, `policy_version`, `revoked_keys`, transactional `approve --prev-spec` | **Implemented** | Pure Blood (`std.crypto.ed25519`) & Python (`cryptography`), byte-identical RFC 8032 signatures |
| Structured-stage Python ↔ Blood conformance corpus & grammar-based differential VC fuzzer | **Implemented** | `stage` JSON CLI (`parse-spec`/`parse-impl`/`check-vir`/`verify`) + `conformance/check_parity.py` + Hypothesis `test_grammar_differential.py` |
| Independent Typed VIR interpreters & systematic multi-program VIR-to-Native translation validation | **Implemented (Differential Suite)** | Standalone VIR interpreters (`vir_interp.py`, `vir_interp.blood`) + `conformance/translation_validate.py` comparing `VIRExec(P, x)` vs. `NativeExec(compile(P), x)` across curated boundary cases, seeded generated programs, `i64`/`bool` returns, and runtime trap agreement |
| Mechanized Lean 4 whole-function symbolic execution & VC soundness proof + 3-way constructor drift gate | **Implemented (Full `i64`/`bool` Core)** | [formal/AxiomCore.lean](../formal/AxiomCore.lean) mechanizes all 21 `VirExpr` & 4 `VirStmt` constructors, `symExecExpr`, `symExecStmts`, `generateFunctionVCs`, `smt_ident_disjoint`, `symExecExpr_sound`, `symExecStmts_sound`, and whole-function `function_vc_soundness` (zero `sorry`s); `conformance/check_vir_matrix.py` enforces 3-way Python↔Blood↔Lean constructor parity in CI |
| 5-dimension structured `RefinementResult` (`signature`, `precondition`, `postcondition`, `effects`, `frame`) | **Implemented** | Explicit `Refuted > Unknown > Verified` aggregation in Blood & Python |
| Independent Alethe proof checking via `cvc5` + Carcara 1.2.0 (`ProofChecked`) | **Implemented (Python) / Planned (Blood CLI)** | Hole-free `valid` Carcara checks in CI with audited `axiom_core.rare`; Blood CLI emits honest `SolverVerified` |
| Contracted `std.sys.*` OS/Network/Thread/Console bindings | **Implemented (Blood)** | External inputs modeled as unconstrained symbolic `i64`; recorded under `stdlib_trust_boundary:*` |
| Native executable compilation (`blood axiom build`) | **Implemented (Trusted LLVM backend)** | Gated behind SIS + Z3; records `llvm_backend_unverified` |
| Structs, enums, arrays/slices, `forall` quantifiers, persistent invariants | **Planned** | Not yet in parser or VC gen |
| `while`/`for` loops, loop invariants, termination `decreases` measures | **Explicitly Unsupported** | Rejected by parser; recursion cycles rejected fail-closed in VIR |
| Heap aliasing, path-sensitive `modifies { a.b }`, exceptions/cancellation | **Explicitly Unsupported** | Current `modifies` covers positional parameter frames only |
| Specification mutation testing (`axiom mutate`) | **Planned** | Not yet implemented |
| Verified IR-to-machine-code lowering (`End-to-End` tier) | **Planned (Long-term research)** | Blood/LLVM backend remains in the TCB |

---

## 3. Source-to-VC Operational Semantics Mapping & Assurance Distinction

Axiom explicitly separates four distinct levels of semantic assurance so none is overstated:

| Assurance Level | Mechanism | Scope |
|---|---|---|
| **1. Normative Specification** | This document (Section 3.1–3.4) | Full implemented `i64`/`bool` core |
| **2. Independent Executable Semantics** | AST interpreter ([semantics.py](../prototype-py/src/axiom/semantics.py)) + Typed VIR interpreters ([vir_interp.py](../prototype-py/src/axiom/vir_interp.py), [vir_interp.blood](../compiler/axiom/vir_interp.blood)) | Full implemented `i64`/`bool` core |
| **3. Differential, Grammar-Fuzz & Translation Validation** | Hypothesis grammar fuzzer ([test_grammar_differential.py](../prototype-py/tests/test_grammar_differential.py)) + structured-stage Python↔Blood parity ([check_parity.py](../conformance/check_parity.py)) + multi-program VIR-vs-native translation validation ([translation_validate.py](../conformance/translation_validate.py)) | Empirical soundness, parity & lowering evidence (not a formal proof of LLVM correctness) |
| **4. Machine-Checked Mathematical Proof** | Lean 4 whole-function core ([formal/AxiomCore.lean](../formal/AxiomCore.lean)): `smt_ident_disjoint`, `symExecExpr_sound`, `symExecStmts_sound`, and `function_vc_soundness` + 3-way drift gate ([check_vir_matrix.py](../conformance/check_vir_matrix.py)) | Full `i64`/`bool` VIR core (all 21 `VirExpr` + 4 `VirStmt` constructors, branch-sensitive symbolic execution, short-circuit guards, lexical shadowing, inter-procedural contract composition; zero `sorry`s) |

### 3.0 Disjoint Symbolic Identity (`SymbolId`)
During lowering to Typed VIR (`VerifiedFnIR`), every parameter and `let` binding (including shadowed locals) receives a unique integer `SymbolId` (`id >= 1`, with `0` reserved for `result`). VC generation maps `SymbolId` to `ax_sym_<id>` and generated call results to `ax_call_<counter>`. Raw source identifiers never enter Z3/SMT-LIB2 declarations, eliminating user-vs-generated variable collisions by construction.

### 3.1 Value Domain & Arithmetic
- Every `i64` parameter $x$ carries the entry assumption $\text{I64\_MIN} \le x \le \text{I64\_MAX}$ where $\text{I64\_MIN} = -2^{63}$ and $\text{I64\_MAX} = 2^{63} - 1$.
- Specifications (`requires`, `ensures`) are evaluated over mathematical integers $\mathbb{Z}$ (no overflow traps in logical assertions), while function bodies use checked 64-bit semantics.
- Every body arithmetic expression emits safety VCs under **only** the path conditions and callee postcondition assumptions established strictly **prior** to evaluating that expression:
  - Unary `-e`: emits `negation_overflow`: $\text{bounds}(-v)$.
  - `e1 + e2`, `e1 - e2`, `e1 * e2`: emits `add_overflow` / `sub_overflow` / `mul_overflow`: $\text{bounds}(v_1 \circ v_2)$.
  - `e1 / e2`: emits `div_by_zero` ($v_2 \neq 0$) and `div_overflow` ($\neg(v_1 = \text{I64\_MIN} \land v_2 = -1)$), yielding hardware-faithful truncating-toward-zero quotient $\operatorname{trunc\_div}(v_1, v_2)$.
  - `e1 % e2`: emits `mod_by_zero` ($v_2 \neq 0$) and `mod_overflow` ($\neg(v_1 = \text{I64\_MIN} \land v_2 = -1)$), yielding $v_1 - \operatorname{trunc\_div}(v_1, v_2) \cdot v_2$.

### 3.2 Short-Circuit & Conditional Expressions
- For `e1 && e2` and `e1 => e2`: `e1` is translated first; all safety VCs $G$ and call assumptions $A$ emitted while translating `e2` are guarded as $(v_1 \Rightarrow G)$ and $(v_1 \Rightarrow A)$.
- For `e1 || e2`: RHS VCs and call assumptions are guarded by $(\neg v_1 \Rightarrow G)$ and $(\neg v_1 \Rightarrow A)$.
- For `if c { e_t } else { e_e }`: `then` VCs/assumptions are isolated and guarded by $v_c$; `else` VCs/assumptions are isolated and guarded by $\neg v_c$ (no leakage between branches).

### 3.3 Statements, Scoping & Path Conditions
- `let x = e;`: evaluates `e` under current path conditions, stamps emitted safety VCs with current path conditions, then binds `x` to the resulting symbolic term in the local environment (lexical shadowing creates a fresh mapping without mutating prior references).
- `if c { S_t } else { S_e }`: evaluates `c` first, then forks symbolic execution into two isolated path environments with path condition $v_c$ (then) and $\neg v_c$ (else).
- `return e;`: terminates the current path with return term $v_e$; VIR statically enforces that all control-flow paths return a value of the declared return type.

### 3.4 Function Calls & Acyclic Call-Graph Soundness
- VIR rejects (1) any call to a non-stdlib function declared in `.spec.ax` that lacks an implementation in `.impl.ax`, and (2) any direct or mutual recursion cycle in the implementation call graph (`f -> ... -> f`).
- At a call site `g(a_1, ..., a_n)`:
  1. Caller emits a safety VC for every `requires` clause of `g` under `[p_i := a_i]` using **only** assumptions prior to the call.
  2. A fresh symbolic return variable `r` is introduced with `i64` bounds (if `g` returns `i64`), and `g`'s `ensures` clauses under `[p_i := a_i, result := r]` are added to subsequent path assumptions.

---

## 4. Specification Integrity, Refinement & Consistency Semantics

### 4.1 Consistency vs. Refinement vs. Adequacy
Axiom keeps these three questions strictly separate:
- **Consistency:** Is $\exists \vec{x}.\, \text{bounds}(\vec{x}) \land P(\vec{x})$ satisfiable, and is $\exists \vec{x}, r.\, \text{bounds}(\vec{x}, r) \land P(\vec{x}) \land Q(\vec{x}, r)$ satisfiable? (Rejects contradictory contracts; does *not* prove adequacy.)
- **Refinement ($S' \sqsubseteq S$):** Does proposed spec $S' = (\Sigma', P', Q', E', M')$ preserve every guarantee of approved spec $S = (\Sigma, P, Q, E, M)$? Evaluated explicitly across 5 dimensions:
  1. `signature_status`: exact parameter arity, parameter types, and return type match.
  2. `effects_status`: $E' \subseteq E$.
  3. `frame_status`: $M' \subseteq M$ (positional parameter subset; current v0.3 scope is non-aliased parameter frames only — heap paths, aliasing, exceptions, and divergence semantics are future work).
  4. `precondition_status`: $\text{bounds}(\vec{x}) \land P(\vec{x}) \Rightarrow P'(\vec{x})$.
  5. `postcondition_status`: $\text{bounds}(\vec{x}, r) \land P(\vec{x}) \land Q'(\vec{x}, r) \Rightarrow Q(\vec{x}, r)$.
  Overall `status` is aggregated strictly: `Refuted` if any dimension is `Refuted`; else `Unknown` if any is `Unknown`; `Verified` only if all 5 are `Verified`.
- **Adequacy:** Does $S$ match human intent? Remains a requirements-engineering and human review responsibility supported by Layer 1 governance.

---

## 5. Governance & Proof Manifest Schemas (`format_version: "0.3"`)

### 5.1 Trusted Key Registry (`.sis.keys.json`)
```json
{
  "format_version": "0.3",
  "project_id": "org/project",
  "policy_version": 1,
  "min_approvals": 2,
  "authorized_keys": [
    { "key_id": "alice", "public_key_hex": "<64 lowercase hex>", "role": "spec-owner" },
    { "key_id": "bob", "public_key_hex": "<64 lowercase hex>", "role": "reviewer" }
  ],
  "revoked_keys": []
}
```

### 5.2 Signed Approval Lockfile (`.sis.lock`)
Every Ed25519 signature covers the exact UTF-8 byte sequence (byte-identical between Python and native Blood):
```text
axiom-sis-v0.3|proj=<project_id>|pol=<policy_version>|reg=<registry_hash>|fn=<name>|ver=<version>|spec=<spec_merkle_hash>|cfg=<config_hash>|key=<key_id>|breaking=<true|false>
```
Verification in signed mode **mandates** a non-empty `registry_hash` in `.sis.lock` matching `registry_canonical_hash(.sis.keys.json)`, $\ge \text{min\_approvals}$ distinct, non-revoked `key_id`s from `.sis.keys.json`, matching `project_id`, `policy_version`, `config_hash`, function `version`, and `spec_merkle_hash`. When `--expected-registry-hash`, `AXIOM_EXPECTED_REGISTRY_HASH`, or `axiom.json`'s `pinned_registry_hash` is set, the registry's canonical hash must match that external trust root exactly (failing closed otherwise).

### 5.3 Proof Artifact Manifest (`.proof.json`)
`overall_status` is strictly one of:
- `"ProofChecked"` — Every VC was proven `unsat` by `cvc5` with an Alethe certificate independently verified as hole-free `valid` by Carcara 1.2.0.
- `"SolverVerified"` — Every VC returned `unsat` from the SMT solver and provenance hashes are bound, but independent Carcara proof checking was not run (`"smt_solver_unverified_proof"` is listed in `trusted_assumptions`).
- `"NotVerified"` — One or more obligations were `Refuted` or `Unknown`.

Every disabled policy knob, unsigned approval (`"governance:unsigned_approval"`), stdlib boundary (`"stdlib_trust_boundary:<fn>"`), and unverified native backend (`"llvm_backend_unverified"`) is recorded explicitly in `trusted_assumptions`.
