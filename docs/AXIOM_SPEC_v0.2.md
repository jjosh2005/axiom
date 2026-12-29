> **Historical Document:** This `v0.2` specification has been superseded by the normative **[AXIOM_SPEC_v0.3.md](AXIOM_SPEC_v0.3.md)** (and [THREAT_MODEL.md](THREAT_MODEL.md)). It is retained for historical design traceability.

# AXIOM
## Language and Compiler Technical Specification

**Document type:** Technical Design Specification  
**Version:** 0.2 — Formalized Architecture & Prototype Specification  
**Implementation strategy:** Standalone prototype frontend/verifier (v0.1–v0.2), integrating with Blood compiler (Phase 2+)  
**Target architecture:** LLVM (Safe–Functional tiers) / Verified Backend (End-to-end tier)  
**Primary domain:** Systems programming and formally verified software

---

## Changelog from v0.1 to v0.2

1. **Decoupled Backend Strategy:** Separated LLVM compilation (`Safe`–`Functional` tiers) from verified compilation (`End-to-end` tier), removing the unsound claim of proving semantic preservation through LLVM.
2. **Corrected SIS Refinement Calculus:** Fixed postcondition refinement to conditional strengthening $(P \land Q') \Rightarrow Q$, and added effect subtyping ($E' \subseteq E$) and frame preservation ($M' \subseteq M$).
3. **Merkle Specification Hashing:** Replaced raw-source hashing with canonical AST Merkle hashing over transitive type, predicate, and effect dependencies.
4. **Unified Core Logic & Arithmetic Semantics:** Defined mathematical-integer ($\mathbb{Z}$) semantics for contracts with explicit overflow VCs for machine integers, and specified an SMT-LIB2 / Alethe proof-certificate architecture for independent proof checking.
5. **Coherent Ownership & Effect Syntax:** Aligned surface syntax with Blood's origin-based borrowing (`x`, `mut x`, `move x`) and `needs` clauses; clarified affine-by-default resources vs. strict linear scopes; added `pure`/`ghost` contract rules and `modifies` framing.
6. **Two-Phase SIS Pipeline & Editorial Fixes:** Split SIS into pre-verification (approval, Merkle hash, refinement) and post-verification (artifact binding) gates; fixed Section 8.4 syntax error; merged duplicate FFI sections.

---

# 1. Project Overview

## 1.1 Purpose

Axiom is a general-purpose systems programming language designed to combine low-level resource control with formal specification and machine-checked correctness.

It synthesizes ideas from two systems languages:

- **Blood:** Origin-based ownership without lifetime annotations, service-based effects (`needs`), structured concurrency, and fast incremental native compilation.
- **Rattle:** Dependent types, formal `requires`/`ensures` contracts, machine-checked proofs, and verified compilation.

Axiom establishes an auditable chain connecting:

1. Approved human intent (requirements and behavioral models).
2. Independently governed formal specifications (`.spec.ax`).
3. Executable implementations (`.impl.ax`).
4. Independently checked proof artifacts (`.proof.json`).
5. Target-appropriate compilation with an explicit Trusted Computing Base (TCB).

## 1.2 Design Objectives

| Objective | Description |
|---|---|
| Performance | Native compilation with predictable, GC-free resource usage |
| Memory safety | Statically checked ownership and borrowing |
| Behavioral correctness | Formal preconditions, postconditions, frames, and invariants |
| Specification integrity | Cryptographic & logical protection against silent contract weakening |
| Effect containment | Explicit capability/effect tracking and handler injection |
| Concurrency | Structured concurrency and static data-race prevention |
| Interoperability | Explicit C ABI and OS trust boundaries |
| Portability | Linux, Windows, macOS, and WebAssembly |

---

# 2. Foundational Design Dimensions

Axiom integrates five orthogonal correctness dimensions:

1. **Resource correctness:** Ownership, affine/linear tracking, and regions guarantee memory and resource safety.
2. **Behavioral correctness:** Contracts (`requires`, `ensures`, `modifies`, `invariant`) specify valid inputs, outputs, and state transitions.
3. **Effect correctness:** Effect clauses (`needs`) bound permitted external interactions.
4. **Mathematical correctness:** Verification Condition (VC) generation and independent proof checking establish that implementations satisfy contracts.
5. **Specification integrity:** The Specification Integrity System (SIS) ensures approved specifications cannot be silently weakened, bypassed, or desynchronized from proofs.

---

# 3. Compiler & Verification Architecture

## 3.1 Implementation Strategy

To avoid tying early formal-verification research to a fast-moving pre-alpha self-hosted compiler:

- **Stage 1 (Prototype / v0.1–v0.2):** Build a standalone Axiom frontend, typed IR, VC generator, SMT bridge, and SIS engine over a clean Blood-compatible core subset. Validate the full SIS lifecycle and all acceptance criteria independently.
- **Stage 2 (Blood Integration):** Integrate Axiom's typed IR, effect checker, and SIS pipeline with the Blood compiler once Blood's origin-based borrow checker is audited and stable. Blood's existing type and ownership passes must be independently audited before inclusion in Axiom's TCB.

## 3.2 Pipeline Architecture

SIS operates at **two distinct checkpoints**: a fast **Pre-Verification Gate** (before invoking the SMT solver on implementations) and a **Post-Verification Binding** step (after independent proof checking succeeds).

```text
   SPEC (.spec.ax) + LOCK (.sis.lock)          IMPL (.impl.ax)
                   |                                  |
                   v                                  v
        Canonical Spec Parser                  Impl Parser &
       & Merkle AST Hasher                    Type / Effect Check
                   |                                  |
                   v                                  |
     +---------------------------+                    |
     |   SIS Pre-Verification    |                    |
     | - Approval & Hash Check   |                    |
     | - Consistency Check       |                    |
     | - Spec Refinement (S'<=S) |                    |
     +---------------------------+                    |
                   | (Approved Spec)                  |
                   +-----------------+----------------+
                                     |
                                     v
                        Ownership & Effect Analysis
                                     |
                                     v
                         Typed Verification IR (VIR)
                                     |
                                     v
                      Verification Condition Generation
                                     |
                                     v
                      Untrusted Proof Producers (Z3 / cvc5 / AI)
                                     | (Proof Certificate)
                                     v
                      Independent Small-Kernel Proof Checker
                                     |
                                     v
                     +-------------------------------+
                     |  SIS Post-Verification Bind   |
                     | (Impl + Spec + Proof Manifest)|
                     +-------------------------------+
                                     |
                      +--------------+--------------+
                      |                             |
             (Safe..Functional)                (End-to-End)
                      v                             v
                LLVM Backend               Verified Lowering Backend
                      |                             |
                      v                             v
              Native Executable          Proof-Carrying Machine Code
```

---

# 4. Type System & Arithmetic Semantics

## 4.1 Static Typing & ADTs

Axiom uses static typing with local type inference and mandatory explicit signatures on public items. It supports structs, enums, pattern matching, tuples, generics with trait bounds, `Option<T>`, and `Result<T, E>`.

## 4.2 Integer Semantics (Machine vs. Mathematical)

To prevent soundness bugs between runtime behavior and logical reasoning:

- **Runtime machine integers** (`i32`, `i64`, `u64`, `usize`) have fixed widths and checked arithmetic semantics by default: overflow is a verification failure (a proof obligation), not silent wraparound. Explicit wrapping operations (`wrapping_add`, etc.) model modular bitvector arithmetic.
- **Specification expressions** evaluate over **mathematical integers ($\mathbb{Z}$)** by default (`int`), with automatic coercion from machine integers and explicit range invariants (`MIN <= x && x <= MAX`).

## 4.3 Refinement & Dependent Types

Refinement types attach decidable predicates from the `pure` contract fragment to base types:

```axiom
type Positive = { x: i64 | x > 0 };
type BoundedIndex<N: usize> = { i: usize | i < N };
```

Full dependent types (Phase 5) are deferred until the core contract and proof-kernel architecture is stable.

---

# 5. Ownership, Borrowing & Resources

## 5.1 Unified Ownership Model

Axiom adopts Blood's **origin-based ownership** as its baseline surface model (avoiding explicit lifetime annotations while retaining static single-owner / exclusive-mutability safety):

- `f(x)` — shared read-only borrow.
- `f(mut x)` — exclusive mutable borrow.
- `f(move x)` — ownership transfer (invalidates caller binding).

Loans end at last use (non-lexical scope).

## 5.2 Affine vs. Linear Resources

- **Default resources (files, sockets, locks, heap allocations) are affine:** consumed at most once, with deterministic cleanup (`drop`) on scope exit, error return, or task cancellation.
- **Strict linear resources** (consumed *exactly* once, no implicit drop) are only permitted inside `total` (non-panicking, non-cancellable) scopes where every control-flow path statically discharges the resource.

## 5.3 Regions & `unsafe`

Explicit `region` blocks allow arena allocation where references cannot escape the region scope. `unsafe` blocks establish an explicit trust boundary: `unsafe` code may carry contracts, which are recorded as **trusted assumptions** in the artifact manifest rather than verified proofs.

---

# 6. Effect System

Functions declare external capabilities via `needs` clauses:

```axiom
fn download(url: Url) -> Result<Bytes, NetworkError>
    needs { Network }
```

Core effect categories: `FileSystem`, `Network`, `Clock`, `Random`, `Process`, `Console`, `Database`, `Threading`, plus user-defined effects.

- **Pure functions** have an empty effect set (`needs {}`).
- **Effect propagation** is statically checked across all call chains.
- **Effect handlers** enable deterministic testing and capability narrowing (e.g., scoped directory capabilities instead of ambient `FileSystem`).
- **Effect subtyping:** An implementation with effect set $E'$ satisfies a specification allowing $E$ iff $E' \subseteq E$.

---

# 7. Contract System & Specification Language

## 7.1 Purity & Ghost Fragment

All expressions inside `requires`, `ensures`, `invariant`, and `modifies` must belong to the **`pure` specification fragment**:
- Empty effect set (`needs {}`).
- Terminating (no unbounded loops or unverified recursion).
- Panic-free (no division by zero or out-of-bounds indexing unless guarded).
- Deterministic and side-effect-free.

Ghost variables and ghost predicates (`ghost fn is_sorted(...) -> bool`) exist only for verification and are erased before code generation.

## 7.2 Preconditions, Postconditions, State Transitions & Framing

```axiom
fn divide(a: i64, b: i64) -> i64
    requires { b != 0 && !(a == i64::MIN && b == -1) }
    ensures  { result == a / b }
{
    a / b
}

fn push(mut list: Vec<i32>, value: i32)
    modifies { list }
    ensures  {
        list.len() == old(list.len()) + 1 &&
        list[old(list.len())] == value &&
        forall i: 0 <= i < old(list.len()) => list[i] == old(list[i])
    }
{
    list.push(value);
}
```

- `old(expr)` evaluates `expr` in the pre-state before function execution.
- `modifies { ... }` declares the **frame**: any mutable state not listed in `modifies` is guaranteed unchanged.

## 7.3 Structural Invariants & Re-entrancy

```axiom
struct SortedVec {
    values: Vec<i32>
}

invariant SortedVec {
    forall i, j: 0 <= i && i < j && j < values.len() => values[i] <= values[j]
}
```

- **Visibility rule:** Invariants must hold at entry and exit of every `pub` operation. Inside a `mut self` method, the struct may be temporarily unpacked; private helpers that accept unpacked state must declare `unpacked(self)` so re-entrant calls cannot observe a broken invariant.

---

# 8. Formal Verification & Proof Architecture

## 8.1 Two-Stage Logical Foundation

1. **Automated Verification (v0.1–v0.4):** Verification conditions are lowered to **SMT-LIB2** (first-order logic with linear/non-linear integer arithmetic, arrays, and algebraic data types). Solvers (Z3 initially; cvc5 for Alethe proof emission) act as **untrusted proof producers**.
2. **Independent Proof Checking:** Proof artifacts must be validated by a small, standalone proof checker (e.g., Alethe/Carcara for SMT certificates; a compact dependent kernel in Phase 5 for inductive/manual proofs).
3. **Three-Valued Outcomes:** Every verification query yields `Verified`, `Refuted` (with counterexample), or `Unknown` (timeout / incomplete theory). `Unknown` is **never** promoted to `Verified`.

## 8.2 Verification Levels

| Level | Guarantee | Allowed Backend |
|---|---|---|
| `Safe` | Static type, ownership, and effect safety | LLVM |
| `Contracted` | Declared `requires`/`ensures`/`modifies` verified | LLVM |
| `Total` | `Contracted` + termination & panic freedom | LLVM |
| `Functional` | `Total` + full behavioral model & invariants | LLVM |
| `End-to-End` | `Functional` + verified IR-to-machine-code lowering | Verified Backend only |

---

# 9. Specification Integrity System (SIS)

## 9.1 Core Thesis

**Implementation correctness and specification adequacy are separate problems.** A verifier proves $\text{Impl} \models \text{Spec}$; SIS guarantees that $\text{Spec}$ is the approved, unweakened, auditable specification and that proofs bind cryptographically to exact versions of both.

## 9.2 Artifact Separation

Specifications and implementations live in distinct files:

```text
module/
├── account.spec.ax      # Authoritative contracts, invariants, effects, frames
├── account.impl.ax      # Implementation (cannot alter or weaken .spec.ax)
├── account.sis.lock     # Signed/approved specification registry & Merkle hashes
└── account.proof.json   # Bound verification & proof artifact manifest
```

## 9.3 Canonical Merkle Specification Hashing

Every public specification is hashed over its **canonicalized typed AST** (stripping comments, whitespace, and alpha-normalizing bound variable names) combined with the Merkle hashes of all referenced types, invariants, ghost predicates, and effects:

$$H(S) = \operatorname{SHA256}\!\big(\operatorname{CanonAST}(S) \parallel H(\text{deps}(S))\big)$$

This prevents false invalidation on formatting changes while guaranteeing invalidation whenever any transitive dependency changes.

## 9.4 Formal Refinement Checking

Given an approved specification $S = (P, Q, E, M)$ (precondition, postcondition, effect set, modifies frame) and a proposed replacement $S' = (P', Q', E', M')$, $S'$ is a valid behavioral refinement of $S$ ($S' \sqsubseteq S$) if and only if all four conditions hold:

1. **Precondition weakening:** $P \Rightarrow P'$ (accepts at least all previously valid inputs).
2. **Conditional postcondition strengthening:** $(P \land Q') \Rightarrow Q$ (for all originally valid inputs, guarantees at least the original postcondition).
3. **Effect subtyping:** $E' \subseteq E$ (requires no new external effects).
4. **Frame preservation:** $M' \subseteq M$ (modifies no state outside the original frame).

If any condition fails or returns `Unknown`, $S'$ is **rejected** as a drop-in replacement and requires explicit breaking-change approval by an authorized specification owner.

## 9.5 Specification Consistency & Mutation Testing

- **Consistency checks:** SIS checks $\exists \vec{x}.\, P(\vec{x})$ (precondition satisfiability) and $\forall \vec{x}.\, P(\vec{x}) \Rightarrow \exists r.\, Q(\vec{x}, r)$ (postcondition realizability). If the solver returns `Unsat`, the spec is flagged as contradictory; if `Unknown`, SIS reports `UnconfirmedConsistency` rather than passing silently.
- **Mutation testing:** SIS systematically weakens clauses (e.g., dropping conjuncts from $Q$ or strengthening $P$) to verify that the refinement checker and test suite detect lost guarantees.

## 9.6 Proof Invalidation & Artifact Binding

Every verified artifact manifest binds:
- `spec_merkle_hash`, `spec_version`, `approval_status`
- `impl_canonical_hash`
- `proof_hash` and `proof_checker_status`
- `compiler_version`, `verifier_version`, `solver_version`
- `verification_level` and `trusted_assumptions` (e.g., `unsafe`, FFI)

Any change to the spec, implementation, transitive types/predicates, effect declarations, or verifier version invalidates cached proof status immediately.

---

# 10. Concurrency, Error Handling, Testing & AI Integration

- **Structured Concurrency:** `scope` blocks tie child task lifetimes to parent scopes; ownership prevents unsynchronized mutable aliasing; bounded model checking (Phase 7) verifies finite-state deadlock/protocol properties and is explicitly distinguished from unbounded proofs.
- **Error Handling:** Recoverable errors use `Result<T, E>` (or Blood's `fails` sugar) with postconditions covering both `Ok` and `Err` outcomes. Environmental failures (I/O, network) are modeled explicitly.
- **Layered Testing:** Combines unit testing, contract-derived property-based testing with deterministic effect handlers, bounded model checking, and SIS mutation testing.
- **AI-Assisted Development:** Machine-readable JSON diagnostics and counterexamples allow AI agents to propose implementations, invariants, and proofs. AI is strictly outside the TCB: *AI proposes; the independent verifier and SIS decide.*

---

# 11. Foreign Function Interface & Trust Boundaries

Foreign C/OS functions are declared with explicit `extern` contracts. By default:
- Foreign implementations are **unverified trust boundaries**.
- Any function transitively calling an unverified `extern` function records that dependency in `trusted_assumptions` and cannot claim `End-to-End` verification without a verified wrapper or cross-language proof.

---

# 12. Initial Prototype Scope & Acceptance Criteria

## 12.1 Prototype Scope (v0.1 Implementation)

1. Standalone Axiom lexer, parser, and AST for separate `.spec.ax` and `.impl.ax` files.
2. Static type checker and effect checker (`i64`, `bool`, `needs { ... }`, `requires`, `ensures`, `modifies`).
3. Typed Verification IR (VIR) and Weakest-Precondition / symbolic Verification Condition (VC) generator with overflow checks.
4. SMT solver integration (Z3) with strict `Verified` / `Refuted` / `Unknown` tri-state handling and counterexample extraction.
5. Canonical AST Merkle hashing for specifications and implementations.
6. SIS approval lockfile (`.sis.lock`) and authorization gate.
7. SIS refinement checker verifying $P \Rightarrow P'$, $(P \land Q') \Rightarrow Q$, $E' \subseteq E$, and $M' \subseteq M$.
8. SIS consistency checker (precondition satisfiability & postcondition contradiction detection).
9. Proof artifact manifest (`.proof.json`) with automatic invalidation on spec, impl, or proof tampering.

## 12.2 Acceptance Criteria

| # | Test Case | Expected Result |
|---|---|---|
| 1 | Correct implementation satisfies approved contract | `Verified` (Accept) |
| 2 | Implementation violates postcondition | `Refuted` (Reject + counterexample) |
| 3 | Implementation requires stronger precondition | `Rejected` (Refinement failure) |
| 4 | Postcondition is weakened ($S' \not\sqsubseteq S$) | `Rejected` as replacement |
| 5 | Effect set is expanded ($E' \not\subseteq E$) | `Rejected` as replacement |
| 6 | Contract is contradictory (unsatisfiable `requires` or impossible `ensures`) | `Flagged / Rejected` |
| 7 | Specification changes | Invalidates affected proof artifact |
| 8 | Implementation changes | Invalidates & rechecks affected proofs |
| 9 | Specification Merkle hash differs from approved lockfile | Requires new approval |
| 10 | Unverified or tampered proof artifact | Rejects verified status |
| 11 | Solver returns `unknown` | Never claims `Verified` |
