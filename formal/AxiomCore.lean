/-
  Axiom v0.3.3 — Mechanized Core Semantics & VC Soundness Proof (Lean 4)

  Zero-dependency formalization (Lean 4 `Init` only, completely proof-complete)
  of Axiom's Typed Verification IR (VIR) expression core:
    1. Disjointness of source `SymbolId` (`ax_sym_<id>`) and generated `CallId`
       (`ax_call_<n>`) SMT identifiers (`theorem smt_ident_disjoint`).
    2. Checked 64-bit signed integer arithmetic, truncating division/remainder,
       and short-circuit boolean operational semantics (`evalExpr`).
    3. Verification Condition safety predicate (`vcSafe`) and pure denotational
       semantics (`denoteExpr`).
    4. Soundness theorem (`theorem vc_soundness`): if every VC safety condition
       generated for a well-typed VIR expression holds in `env`, concrete
       operational evaluation never traps and produces `some (denoteExpr env e)`.
-/

namespace AxiomCore

def I64_MIN : Int := -(2 ^ 63 : Int)
def I64_MAX : Int := (2 ^ 63 : Int) - 1

def inBounds (n : Int) : Bool :=
  decide (I64_MIN ≤ n ∧ n ≤ I64_MAX)

/-- Compiler-allocated unique symbol identifier (disjoint from source names). -/
abbrev SymbolId := Nat

/-- Compiler-allocated fresh call-result identifier. -/
abbrev CallId := Nat

/-- Structurally disjoint SMT constant namespaces. -/
inductive SmtIdent where
  | sym (id : SymbolId)
  | call (id : CallId)
  | ret
  deriving DecidableEq, Repr

/-- Source symbols and generated call results can NEVER alias in SMT. -/
theorem smt_ident_disjoint (s : SymbolId) (c : CallId) :
    SmtIdent.sym s ≠ SmtIdent.call c := by
  intro h
  cases h

theorem smt_sym_ret_disjoint (s : SymbolId) :
    SmtIdent.sym s ≠ SmtIdent.ret := by
  intro h
  cases h

theorem smt_call_ret_disjoint (c : CallId) :
    SmtIdent.call c ≠ SmtIdent.ret := by
  intro h
  cases h

/-- Runtime values in the `i64`/`bool` core. -/
inductive Val where
  | int (v : Int)
  | bool (v : Bool)
  deriving DecidableEq, Repr

/-- Typed VIR expression subset (indexed solely by `SymbolId`). -/
inductive VirExpr where
  | constI64 (v : Int)
  | constBool (b : Bool)
  | varI64 (id : SymbolId)
  | varBool (id : SymbolId)
  | checkedNeg (e : VirExpr)
  | boolNot (e : VirExpr)
  | checkedAdd (l r : VirExpr)
  | checkedSub (l r : VirExpr)
  | checkedMul (l r : VirExpr)
  | checkedTruncDiv (l r : VirExpr)
  | checkedTruncMod (l r : VirExpr)
  | eqInt (l r : VirExpr)
  | ltInt (l r : VirExpr)
  | shortAnd (l r : VirExpr)
  | shortOr (l r : VirExpr)
  | selectInt (c t e : VirExpr)

/-- Typed environment mapping `SymbolId` to bounded `i64` or `bool` values. -/
structure Env where
  ints : SymbolId → Int
  bools : SymbolId → Bool

/-- Hardware-faithful truncating-toward-zero integer division (Lean `Int.tdiv`). -/
def truncDiv (a b : Int) : Int := Int.tdiv a b

/-- Hardware-faithful truncating-toward-zero integer remainder (Lean `Int.tmod`). -/
def truncMod (a b : Int) : Int := Int.tmod a b

/-- Division/modulo safety predicate: divisor is nonzero and not `I64_MIN / -1`. -/
def divSafe (l r : Int) : Bool :=
  r != 0 && !(l == I64_MIN && r == -1)

/-- Pure mathematical denotation (mirrors SMT-LIB2 term translation). -/
def denoteInt (env : Env) : VirExpr → Int
  | .constI64 v => v
  | .varI64 id => env.ints id
  | .checkedNeg e => -(denoteInt env e)
  | .checkedAdd l r => denoteInt env l + denoteInt env r
  | .checkedSub l r => denoteInt env l - denoteInt env r
  | .checkedMul l r => denoteInt env l * denoteInt env r
  | .checkedTruncDiv l r => truncDiv (denoteInt env l) (denoteInt env r)
  | .checkedTruncMod l r => truncMod (denoteInt env l) (denoteInt env r)
  | .selectInt c t e => if denoteBool env c then denoteInt env t else denoteInt env e
  | _ => 0
where
  denoteBool (env : Env) : VirExpr → Bool
    | .constBool b => b
    | .varBool id => env.bools id
    | .boolNot e => !(denoteBool env e)
    | .eqInt l r => decide (denoteInt env l = denoteInt env r)
    | .ltInt l r => decide (denoteInt env l < denoteInt env r)
    | .shortAnd l r => denoteBool env l && denoteBool env r
    | .shortOr l r => denoteBool env l || denoteBool env r
    | _ => false

/-- Concrete checked operational semantics (`none` denotes a runtime trap). -/
def evalInt (env : Env) : VirExpr → Option Int
  | .constI64 v => if inBounds v then some v else none
  | .varI64 id => some (env.ints id)
  | .checkedNeg e => do
      let v ← evalInt env e
      if inBounds (-v) then some (-v) else none
  | .checkedAdd l r => do
      let lv ← evalInt env l
      let rv ← evalInt env r
      if inBounds (lv + rv) then some (lv + rv) else none
  | .checkedSub l r => do
      let lv ← evalInt env l
      let rv ← evalInt env r
      if inBounds (lv - rv) then some (lv - rv) else none
  | .checkedMul l r => do
      let lv ← evalInt env l
      let rv ← evalInt env r
      if inBounds (lv * rv) then some (lv * rv) else none
  | .checkedTruncDiv l r => do
      let lv ← evalInt env l
      let rv ← evalInt env r
      if divSafe lv rv then some (truncDiv lv rv) else none
  | .checkedTruncMod l r => do
      let lv ← evalInt env l
      let rv ← evalInt env r
      if divSafe lv rv then some (truncMod lv rv) else none
  | .selectInt c t e => do
      let cv ← evalBool env c
      if cv then evalInt env t else evalInt env e
  | _ => none
where
  evalBool (env : Env) : VirExpr → Option Bool
    | .constBool b => some b
    | .varBool id => some (env.bools id)
    | .boolNot e => do
        let v ← evalBool env e
        some (!v)
    | .eqInt l r => do
        let lv ← evalInt env l
        let rv ← evalInt env r
        some (decide (lv = rv))
    | .ltInt l r => do
        let lv ← evalInt env l
        let rv ← evalInt env r
        some (decide (lv < rv))
    | .shortAnd l r => do
        let lv ← evalBool env l
        if lv then evalBool env r else some false
    | .shortOr l r => do
        let lv ← evalBool env l
        if lv then some true else evalBool env r
    | _ => none

/-- Exact safety Verification Conditions emitted by Axiom's VC generator. -/
def vcSafeInt (env : Env) : VirExpr → Prop
  | .constI64 v => inBounds v = true
  | .varI64 _ => True
  | .checkedNeg e => vcSafeInt env e ∧ inBounds (-(denoteInt env e)) = true
  | .checkedAdd l r =>
      vcSafeInt env l ∧ vcSafeInt env r ∧ inBounds (denoteInt env l + denoteInt env r) = true
  | .checkedSub l r =>
      vcSafeInt env l ∧ vcSafeInt env r ∧ inBounds (denoteInt env l - denoteInt env r) = true
  | .checkedMul l r =>
      vcSafeInt env l ∧ vcSafeInt env r ∧ inBounds (denoteInt env l * denoteInt env r) = true
  | .checkedTruncDiv l r =>
      vcSafeInt env l ∧ vcSafeInt env r ∧
      divSafe (denoteInt env l) (denoteInt env r) = true
  | .checkedTruncMod l r =>
      vcSafeInt env l ∧ vcSafeInt env r ∧
      divSafe (denoteInt env l) (denoteInt env r) = true
  | .selectInt c t e =>
      vcSafeBool env c ∧
      (denoteInt.denoteBool env c = true → vcSafeInt env t) ∧
      (denoteInt.denoteBool env c = false → vcSafeInt env e)
  | _ => False
where
  vcSafeBool (env : Env) : VirExpr → Prop
    | .constBool _ => True
    | .varBool _ => True
    | .boolNot e => vcSafeBool env e
    | .eqInt l r => vcSafeInt env l ∧ vcSafeInt env r
    | .ltInt l r => vcSafeInt env l ∧ vcSafeInt env r
    | .shortAnd l r =>
        vcSafeBool env l ∧ (denoteInt.denoteBool env l = true → vcSafeBool env r)
    | .shortOr l r =>
        vcSafeBool env l ∧ (denoteInt.denoteBool env l = false → vcSafeBool env r)
    | _ => False

/--
  Core VC Soundness Theorem (mutually proved for `i64` and `bool` expressions):
  If every safety VC emitted for `e` holds in `env`, then concrete checked execution of `e`
  never traps and evaluates to `some (denote env e)`.
-/
theorem vc_soundness (env : Env) :
    ∀ e : VirExpr,
      (vcSafeInt env e → evalInt env e = some (denoteInt env e)) ∧
      (vcSafeInt.vcSafeBool env e → evalInt.evalBool env e = some (denoteInt.denoteBool env e))
  | .constI64 v => by
      constructor
      · intro h
        simp [vcSafeInt] at h
        simp [evalInt, denoteInt, h]
      · intro h; exact False.elim h
  | .constBool b => by
      constructor
      · intro h; exact False.elim h
      · intro _; simp [evalInt.evalBool, denoteInt.denoteBool]
  | .varI64 id => by
      constructor
      · intro _; simp [evalInt, denoteInt]
      · intro h; exact False.elim h
  | .varBool id => by
      constructor
      · intro h; exact False.elim h
      · intro _; simp [evalInt.evalBool, denoteInt.denoteBool]
  | .checkedNeg e => by
      have ih := (vc_soundness env e).1
      constructor
      · intro ⟨he, hb⟩
        simp [evalInt, denoteInt, ih he, hb]
      · intro h; exact False.elim h
  | .boolNot e => by
      have ih := (vc_soundness env e).2
      constructor
      · intro h; exact False.elim h
      · intro he
        simp [evalInt.evalBool, denoteInt.denoteBool, ih he]
  | .checkedAdd l r => by
      have ihl := (vc_soundness env l).1
      have ihr := (vc_soundness env r).1
      constructor
      · intro ⟨hl, hr, hb⟩
        simp [evalInt, denoteInt, ihl hl, ihr hr, hb]
      · intro h; exact False.elim h
  | .checkedSub l r => by
      have ihl := (vc_soundness env l).1
      have ihr := (vc_soundness env r).1
      constructor
      · intro ⟨hl, hr, hb⟩
        simp [evalInt, denoteInt, ihl hl, ihr hr, hb]
      · intro h; exact False.elim h
  | .checkedMul l r => by
      have ihl := (vc_soundness env l).1
      have ihr := (vc_soundness env r).1
      constructor
      · intro ⟨hl, hr, hb⟩
        simp [evalInt, denoteInt, ihl hl, ihr hr, hb]
      · intro h; exact False.elim h
  | .checkedTruncDiv l r => by
      have ihl := (vc_soundness env l).1
      have ihr := (vc_soundness env r).1
      constructor
      · intro ⟨hl, hr, hb⟩
        simp [evalInt, denoteInt, ihl hl, ihr hr, hb]
      · intro h; exact False.elim h
  | .checkedTruncMod l r => by
      have ihl := (vc_soundness env l).1
      have ihr := (vc_soundness env r).1
      constructor
      · intro ⟨hl, hr, hb⟩
        simp [evalInt, denoteInt, ihl hl, ihr hr, hb]
      · intro h; exact False.elim h
  | .eqInt l r => by
      have ihl := (vc_soundness env l).1
      have ihr := (vc_soundness env r).1
      constructor
      · intro h; exact False.elim h
      · intro ⟨hl, hr⟩
        simp [evalInt.evalBool, denoteInt.denoteBool, ihl hl, ihr hr]
  | .ltInt l r => by
      have ihl := (vc_soundness env l).1
      have ihr := (vc_soundness env r).1
      constructor
      · intro h; exact False.elim h
      · intro ⟨hl, hr⟩
        simp [evalInt.evalBool, denoteInt.denoteBool, ihl hl, ihr hr]
  | .shortAnd l r => by
      have ihl := (vc_soundness env l).2
      have ihr := (vc_soundness env r).2
      constructor
      · intro h; exact False.elim h
      · intro ⟨hl, hr⟩
        cases hc : denoteInt.denoteBool env l
        · simp [evalInt.evalBool, denoteInt.denoteBool, ihl hl, hc]
        · simp [evalInt.evalBool, denoteInt.denoteBool, ihl hl, hc, ihr (hr hc)]
  | .shortOr l r => by
      have ihl := (vc_soundness env l).2
      have ihr := (vc_soundness env r).2
      constructor
      · intro h; exact False.elim h
      · intro ⟨hl, hr⟩
        cases hc : denoteInt.denoteBool env l
        · simp [evalInt.evalBool, denoteInt.denoteBool, ihl hl, hc, ihr (hr hc)]
        · simp [evalInt.evalBool, denoteInt.denoteBool, ihl hl, hc]
  | .selectInt c t e => by
      have ihc := (vc_soundness env c).2
      have iht := (vc_soundness env t).1
      have ihe := (vc_soundness env e).1
      constructor
      · intro ⟨hc, ht, he⟩
        cases hv : denoteInt.denoteBool env c
        · simp [evalInt, denoteInt, ihc hc, hv, ihe (he hv)]
        · simp [evalInt, denoteInt, ihc hc, hv, iht (ht hv)]
      · intro h; exact False.elim h

end AxiomCore
