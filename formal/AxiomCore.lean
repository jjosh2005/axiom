/-
  Axiom v0.4 — Mechanized Whole-Function Symbolic Execution & VC Soundness Proof (Lean 4)

  Zero-dependency formalization (Lean 4 `Init` only, completely proof-complete)
  connecting Axiom's complete Typed Verification IR (all 21 `VirExpr` constructors
  and all 4 `VirStmt` constructors) directly to its actual symbolic execution and
  SMT Verification Condition generation algorithm:

    1. Structurally disjoint SMT identifier namespaces (`SmtIdent.sym` vs `SmtIdent.call`
       vs `SmtIdent.ret`) eliminating user-vs-generated variable collisions by construction.
    2. Complete Typed VIR (`VirExpr`, `VirStmt`, `VirSpec`, `VirFn`) matching
       `prototype-py/src/axiom/vir.py` and `compiler/axiom/vir.blood` 1-to-1.
    3. Concrete checked operational semantics (`evalExpr`, `evalStmts`, `evalFn`)
       with hardware-faithful 64-bit signed arithmetic and truncating division/modulo.
    4. Exact symbolic execution & SMT encoding model (`SmtTerm`, `symExecExpr`,
       `symExecStmts`, `generateFunctionVCs`) with monotonic `CallId` allocation,
       guarded short-circuit RHS VCs, isolated conditional branches, and temporal
       pre-call assumption snapshots.
    5. Mechanized soundness theorems:
       - `smt_ident_disjoint`
       - `symExecExpr_sound` (all 21 expression constructors incl. short-circuit & calls)
       - `symExecStmts_sound` (all 4 statement constructors incl. lexical shadowing & branches)
       - `function_vc_soundness` (whole-function `AllFunctionVCsValid -> Requires -> Eval & Ensures`)
-/

namespace AxiomCore

def I64_MIN : Int := -(2 ^ 63 : Int)
def I64_MAX : Int := (2 ^ 63 : Int) - 1
def RESULT_SYM_ID : Nat := 0

def inBounds (n : Int) : Bool :=
  decide (I64_MIN ≤ n ∧ n ≤ I64_MAX)

/-- Hardware-faithful truncating-toward-zero integer division (Lean `Int.tdiv`). -/
def truncDiv (a b : Int) : Int := Int.tdiv a b

/-- Hardware-faithful truncating-toward-zero integer remainder (Lean `Int.tmod`). -/
def truncMod (a b : Int) : Int := Int.tmod a b

/-- Division/modulo safety predicate: divisor is nonzero and not `I64_MIN / -1`. -/
def divSafe (l r : Int) : Bool :=
  r != 0 && !(l == I64_MIN && r == -1)

abbrev SymbolId := Nat
abbrev CallId := Nat
abbrev FnName := String

/-- Structurally disjoint SMT constant namespaces. -/
inductive SmtIdent where
  | sym (id : SymbolId)
  | call (id : CallId)
  | ret
  deriving DecidableEq, Repr

theorem smt_ident_disjoint (s : SymbolId) (c : CallId) :
    SmtIdent.sym s ≠ SmtIdent.call c := by
  intro h; cases h

theorem smt_sym_ret_disjoint (s : SymbolId) :
    SmtIdent.sym s ≠ SmtIdent.ret := by
  intro h; cases h

theorem smt_call_ret_disjoint (c : CallId) :
    SmtIdent.call c ≠ SmtIdent.ret := by
  intro h; cases h

-- ============================================================================
-- 1. Complete Independent Typed VIR (1-to-1 with Python vir.py & Blood vir.blood)
-- ============================================================================

inductive VirType where
  | i64
  | bool
  deriving DecidableEq, Repr

inductive Val where
  | int (v : Int)
  | bool (v : Bool)
  deriving DecidableEq, Repr

def valHasType : Val → VirType → Prop
  | .int v, .i64 => inBounds v = true
  | .bool _, .bool => True
  | _, _ => False

/-- Complete Typed VIR expression language (all 21 constructors). -/
inductive VirExpr where
  | constI64 (value : Int)
  | constBool (value : Bool)
  | var (symId : SymbolId) (ty : VirType)
  | checkedNeg (operand : VirExpr)
  | boolNot (operand : VirExpr)
  | checkedAdd (left right : VirExpr)
  | checkedSub (left right : VirExpr)
  | checkedMul (left right : VirExpr)
  | checkedTruncDiv (left right : VirExpr)
  | checkedTruncMod (left right : VirExpr)
  | eq (left right : VirExpr)
  | ne (left right : VirExpr)
  | lt (left right : VirExpr)
  | le (left right : VirExpr)
  | gt (left right : VirExpr)
  | ge (left right : VirExpr)
  | shortAnd (left right : VirExpr)
  | shortOr (left right : VirExpr)
  | implies (left right : VirExpr)
  | select (cond thenExpr elseExpr : VirExpr) (ty : VirType)
  | call (callee : FnName) (args : List VirExpr) (retTy : VirType)

/-- Complete Typed VIR statement language (all 4 constructors). -/
inductive VirStmt where
  | bind (symId : SymbolId) (ty : VirType) (value : VirExpr)
  | discard (value : VirExpr)
  | branch (cond : VirExpr) (thenBody elseBody : List VirStmt)
  | ret (value : VirExpr)

structure VirParam where
  id : SymbolId
  ty : VirType
  deriving DecidableEq, Repr

structure VirSpec where
  name : FnName
  params : List VirParam
  retTy : VirType
  requires : List VirExpr
  ensures : List VirExpr

structure VirFn where
  name : FnName
  params : List VirParam
  retTy : VirType
  requires : List VirExpr
  ensures : List VirExpr
  body : List VirStmt

-- ============================================================================
-- 2. SMT Term & Formula Language (Exact Model of vcgen.py / smt.blood Encoding)
-- ============================================================================

inductive SmtTerm where
  | intLit (v : Int)
  | boolLit (b : Bool)
  | ident (x : SmtIdent)
  | neg (e : SmtTerm)
  | not (e : SmtTerm)
  | add (l r : SmtTerm)
  | sub (l r : SmtTerm)
  | mul (l r : SmtTerm)
  | truncDiv (l r : SmtTerm)
  | truncMod (l r : SmtTerm)
  | eq (l r : SmtTerm)
  | ne (l r : SmtTerm)
  | lt (l r : SmtTerm)
  | le (l r : SmtTerm)
  | gt (l r : SmtTerm)
  | ge (l r : SmtTerm)
  | and (l r : SmtTerm)
  | or (l r : SmtTerm)
  | imp (l r : SmtTerm)
  | ite (c t e : SmtTerm)
  | inBoundsTerm (e : SmtTerm)
  | divSafeTerm (l r : SmtTerm)

abbrev SmtVal := SmtIdent → Val

def evalSmtTerm (μ : SmtVal) : SmtTerm → Val
  | .intLit v => .int v
  | .boolLit b => .bool b
  | .ident x => μ x
  | .neg e => match evalSmtTerm μ e with | .int v => .int (-v) | _ => .int 0
  | .not e => match evalSmtTerm μ e with | .bool b => .bool (!b) | _ => .bool false
  | .add l r => match evalSmtTerm μ l, evalSmtTerm μ r with | .int a, .int b => .int (a + b) | _, _ => .int 0
  | .sub l r => match evalSmtTerm μ l, evalSmtTerm μ r with | .int a, .int b => .int (a - b) | _, _ => .int 0
  | .mul l r => match evalSmtTerm μ l, evalSmtTerm μ r with | .int a, .int b => .int (a * b) | _, _ => .int 0
  | .truncDiv l r => match evalSmtTerm μ l, evalSmtTerm μ r with | .int a, .int b => .int (truncDiv a b) | _, _ => .int 0
  | .truncMod l r => match evalSmtTerm μ l, evalSmtTerm μ r with | .int a, .int b => .int (truncMod a b) | _, _ => .int 0
  | .eq l r => .bool (decide (evalSmtTerm μ l = evalSmtTerm μ r))
  | .ne l r => .bool (decide (evalSmtTerm μ l ≠ evalSmtTerm μ r))
  | .lt l r => match evalSmtTerm μ l, evalSmtTerm μ r with | .int a, .int b => .bool (decide (a < b)) | _, _ => .bool false
  | .le l r => match evalSmtTerm μ l, evalSmtTerm μ r with | .int a, .int b => .bool (decide (a ≤ b)) | _, _ => .bool false
  | .gt l r => match evalSmtTerm μ l, evalSmtTerm μ r with | .int a, .int b => .bool (decide (a > b)) | _, _ => .bool false
  | .ge l r => match evalSmtTerm μ l, evalSmtTerm μ r with | .int a, .int b => .bool (decide (a ≥ b)) | _, _ => .bool false
  | .and l r => match evalSmtTerm μ l with | .bool false => .bool false | .bool true => evalSmtTerm μ r | _ => .bool false
  | .or l r => match evalSmtTerm μ l with | .bool true => .bool true | .bool false => evalSmtTerm μ r | _ => .bool false
  | .imp l r => match evalSmtTerm μ l with | .bool false => .bool true | .bool true => evalSmtTerm μ r | _ => .bool false
  | .ite c t e => match evalSmtTerm μ c with | .bool true => evalSmtTerm μ t | .bool false => evalSmtTerm μ e | _ => .int 0
  | .inBoundsTerm e => match evalSmtTerm μ e with | .int v => .bool (inBounds v) | _ => .bool false
  | .divSafeTerm l r => match evalSmtTerm μ l, evalSmtTerm μ r with | .int a, .int b => .bool (divSafe a b) | _, _ => .bool false

def holdsFormula (μ : SmtVal) (f : SmtTerm) : Prop :=
  evalSmtTerm μ f = Val.bool true

def holdsAll (μ : SmtVal) (fs : List SmtTerm) : Prop :=
  ∀ f, f ∈ fs → holdsFormula μ f

def TermFreshAt (bound : CallId) : SmtTerm → Prop
  | .intLit _ => True
  | .boolLit _ => True
  | .ident (.sym _) => True
  | .ident .ret => True
  | .ident (.call k) => k ≤ bound
  | .neg e => TermFreshAt bound e
  | .not e => TermFreshAt bound e
  | .add l r => TermFreshAt bound l ∧ TermFreshAt bound r
  | .sub l r => TermFreshAt bound l ∧ TermFreshAt bound r
  | .mul l r => TermFreshAt bound l ∧ TermFreshAt bound r
  | .truncDiv l r => TermFreshAt bound l ∧ TermFreshAt bound r
  | .truncMod l r => TermFreshAt bound l ∧ TermFreshAt bound r
  | .eq l r => TermFreshAt bound l ∧ TermFreshAt bound r
  | .ne l r => TermFreshAt bound l ∧ TermFreshAt bound r
  | .lt l r => TermFreshAt bound l ∧ TermFreshAt bound r
  | .le l r => TermFreshAt bound l ∧ TermFreshAt bound r
  | .gt l r => TermFreshAt bound l ∧ TermFreshAt bound r
  | .ge l r => TermFreshAt bound l ∧ TermFreshAt bound r
  | .and l r => TermFreshAt bound l ∧ TermFreshAt bound r
  | .or l r => TermFreshAt bound l ∧ TermFreshAt bound r
  | .imp l r => TermFreshAt bound l ∧ TermFreshAt bound r
  | .ite c t e => TermFreshAt bound c ∧ TermFreshAt bound t ∧ TermFreshAt bound e
  | .inBoundsTerm e => TermFreshAt bound e
  | .divSafeTerm l r => TermFreshAt bound l ∧ TermFreshAt bound r

def ListFreshAt (bound : CallId) (ts : List SmtTerm) : Prop :=
  ∀ t, t ∈ ts → TermFreshAt bound t

def AgreesUpTo (bound : CallId) (μ₁ μ₂ : SmtVal) : Prop :=
  (∀ s, μ₁ (.sym s) = μ₂ (.sym s)) ∧
  μ₁ .ret = μ₂ .ret ∧
  (∀ k, k ≤ bound → μ₁ (.call k) = μ₂ (.call k))

theorem agreesUpTo_refl (bound : CallId) (μ : SmtVal) : AgreesUpTo bound μ μ :=
  ⟨fun _ => rfl, rfl, fun _ _ => rfl⟩

theorem agreesUpTo_mono {b₁ b₂ : CallId} {μ₁ μ₂ : SmtVal}
    (hle : b₁ ≤ b₂) (h : AgreesUpTo b₂ μ₁ μ₂) : AgreesUpTo b₁ μ₁ μ₂ :=
  ⟨h.1, h.2.1, fun k hk => h.2.2 k (Nat.le_trans hk hle)⟩

theorem agreesUpTo_trans {b : CallId} {μ₁ μ₂ μ₃ : SmtVal}
    (h12 : AgreesUpTo b μ₁ μ₂) (h23 : AgreesUpTo b μ₂ μ₃) : AgreesUpTo b μ₁ μ₃ :=
  ⟨fun s => (h12.1 s).trans (h23.1 s),
   h12.2.1.trans h23.2.1,
   fun k hk => (h12.2.2 k hk).trans (h23.2.2 k hk)⟩

theorem termFreshAt_mono {b₁ b₂ : CallId} (hle : b₁ ≤ b₂) :
    ∀ t : SmtTerm, TermFreshAt b₁ t → TermFreshAt b₂ t
  | .intLit _, _ => trivial
  | .boolLit _, _ => trivial
  | .ident (.sym _), _ => trivial
  | .ident .ret, _ => trivial
  | .ident (.call _), h => Nat.le_trans h hle
  | .neg e, h => termFreshAt_mono hle e h
  | .not e, h => termFreshAt_mono hle e h
  | .add l r, ⟨hl, hr⟩ => ⟨termFreshAt_mono hle l hl, termFreshAt_mono hle r hr⟩
  | .sub l r, ⟨hl, hr⟩ => ⟨termFreshAt_mono hle l hl, termFreshAt_mono hle r hr⟩
  | .mul l r, ⟨hl, hr⟩ => ⟨termFreshAt_mono hle l hl, termFreshAt_mono hle r hr⟩
  | .truncDiv l r, ⟨hl, hr⟩ => ⟨termFreshAt_mono hle l hl, termFreshAt_mono hle r hr⟩
  | .truncMod l r, ⟨hl, hr⟩ => ⟨termFreshAt_mono hle l hl, termFreshAt_mono hle r hr⟩
  | .eq l r, ⟨hl, hr⟩ => ⟨termFreshAt_mono hle l hl, termFreshAt_mono hle r hr⟩
  | .ne l r, ⟨hl, hr⟩ => ⟨termFreshAt_mono hle l hl, termFreshAt_mono hle r hr⟩
  | .lt l r, ⟨hl, hr⟩ => ⟨termFreshAt_mono hle l hl, termFreshAt_mono hle r hr⟩
  | .le l r, ⟨hl, hr⟩ => ⟨termFreshAt_mono hle l hl, termFreshAt_mono hle r hr⟩
  | .gt l r, ⟨hl, hr⟩ => ⟨termFreshAt_mono hle l hl, termFreshAt_mono hle r hr⟩
  | .ge l r, ⟨hl, hr⟩ => ⟨termFreshAt_mono hle l hl, termFreshAt_mono hle r hr⟩
  | .and l r, ⟨hl, hr⟩ => ⟨termFreshAt_mono hle l hl, termFreshAt_mono hle r hr⟩
  | .or l r, ⟨hl, hr⟩ => ⟨termFreshAt_mono hle l hl, termFreshAt_mono hle r hr⟩
  | .imp l r, ⟨hl, hr⟩ => ⟨termFreshAt_mono hle l hl, termFreshAt_mono hle r hr⟩
  | .ite c t e, ⟨hc, ht, he⟩ => ⟨termFreshAt_mono hle c hc, termFreshAt_mono hle t ht, termFreshAt_mono hle e he⟩
  | .inBoundsTerm e, h => termFreshAt_mono hle e h
  | .divSafeTerm l r, ⟨hl, hr⟩ => ⟨termFreshAt_mono hle l hl, termFreshAt_mono hle r hr⟩

theorem evalSmtTerm_agrees {b : CallId} {μ₁ μ₂ : SmtVal} (hag : AgreesUpTo b μ₁ μ₂) :
    ∀ t : SmtTerm, TermFreshAt b t → evalSmtTerm μ₁ t = evalSmtTerm μ₂ t
  | .intLit _, _ => rfl
  | .boolLit _, _ => rfl
  | .ident (.sym s), _ => hag.1 s
  | .ident .ret, _ => hag.2.1
  | .ident (.call k), hk => hag.2.2 k hk
  | .neg e, h => by simp [evalSmtTerm, evalSmtTerm_agrees hag e h]
  | .not e, h => by simp [evalSmtTerm, evalSmtTerm_agrees hag e h]
  | .add l r, ⟨hl, hr⟩ => by simp [evalSmtTerm, evalSmtTerm_agrees hag l hl, evalSmtTerm_agrees hag r hr]
  | .sub l r, ⟨hl, hr⟩ => by simp [evalSmtTerm, evalSmtTerm_agrees hag l hl, evalSmtTerm_agrees hag r hr]
  | .mul l r, ⟨hl, hr⟩ => by simp [evalSmtTerm, evalSmtTerm_agrees hag l hl, evalSmtTerm_agrees hag r hr]
  | .truncDiv l r, ⟨hl, hr⟩ => by simp [evalSmtTerm, evalSmtTerm_agrees hag l hl, evalSmtTerm_agrees hag r hr]
  | .truncMod l r, ⟨hl, hr⟩ => by simp [evalSmtTerm, evalSmtTerm_agrees hag l hl, evalSmtTerm_agrees hag r hr]
  | .eq l r, ⟨hl, hr⟩ => by simp [evalSmtTerm, evalSmtTerm_agrees hag l hl, evalSmtTerm_agrees hag r hr]
  | .ne l r, ⟨hl, hr⟩ => by simp [evalSmtTerm, evalSmtTerm_agrees hag l hl, evalSmtTerm_agrees hag r hr]
  | .lt l r, ⟨hl, hr⟩ => by simp [evalSmtTerm, evalSmtTerm_agrees hag l hl, evalSmtTerm_agrees hag r hr]
  | .le l r, ⟨hl, hr⟩ => by simp [evalSmtTerm, evalSmtTerm_agrees hag l hl, evalSmtTerm_agrees hag r hr]
  | .gt l r, ⟨hl, hr⟩ => by simp [evalSmtTerm, evalSmtTerm_agrees hag l hl, evalSmtTerm_agrees hag r hr]
  | .ge l r, ⟨hl, hr⟩ => by simp [evalSmtTerm, evalSmtTerm_agrees hag l hl, evalSmtTerm_agrees hag r hr]
  | .and l r, ⟨hl, hr⟩ => by simp [evalSmtTerm, evalSmtTerm_agrees hag l hl, evalSmtTerm_agrees hag r hr]
  | .or l r, ⟨hl, hr⟩ => by simp [evalSmtTerm, evalSmtTerm_agrees hag l hl, evalSmtTerm_agrees hag r hr]
  | .imp l r, ⟨hl, hr⟩ => by simp [evalSmtTerm, evalSmtTerm_agrees hag l hl, evalSmtTerm_agrees hag r hr]
  | .ite c t e, ⟨hc, ht, he⟩ => by
      simp [evalSmtTerm, evalSmtTerm_agrees hag c hc, evalSmtTerm_agrees hag t ht, evalSmtTerm_agrees hag e he]
  | .inBoundsTerm e, h => by simp [evalSmtTerm, evalSmtTerm_agrees hag e h]
  | .divSafeTerm l r, ⟨hl, hr⟩ => by simp [evalSmtTerm, evalSmtTerm_agrees hag l hl, evalSmtTerm_agrees hag r hr]

theorem holdsAll_agrees {b : CallId} {μ₁ μ₂ : SmtVal} {fs : List SmtTerm}
    (hag : AgreesUpTo b μ₁ μ₂) (hf : ListFreshAt b fs) (hh : holdsAll μ₁ fs) :
    holdsAll μ₂ fs := by
  intro f hmem
  unfold holdsFormula
  rw [← evalSmtTerm_agrees hag f (hf f hmem)]
  exact hh f hmem

def updateCallVal (μ : SmtVal) (k : CallId) (v : Val) : SmtVal :=
  fun x => if x = SmtIdent.call k then v else μ x

theorem updateCallVal_agrees_below (μ : SmtVal) (c : CallId) (v : Val) :
    AgreesUpTo c μ (updateCallVal μ (c + 1) v) := by
  refine ⟨fun s => ?_, ?_, fun k hk => ?_⟩
  · simp [updateCallVal, smt_ident_disjoint]
  · simp [updateCallVal]
  · have hne : SmtIdent.call k ≠ SmtIdent.call (c + 1) := by
      intro h; injection h with h; subst h; exact Nat.not_succ_le_self c hk
    simp [updateCallVal, hne]

-- ============================================================================
-- 3. Concrete Operational Semantics (Matching vir_interp.py & vir_interp.blood)
-- ============================================================================

abbrev ConcEnv := SymbolId → Val
abbrev CallOracle := FnName → List Val → Option Val

def updateConcEnv (ρ : ConcEnv) (id : SymbolId) (v : Val) : ConcEnv :=
  fun x => if x = id then v else ρ x

def bindParamsConc (params : List VirParam) (args : List Val) (base : ConcEnv) : ConcEnv :=
  match params, args with
  | p :: ps, a :: as => updateConcEnv (bindParamsConc ps as base) p.id a
  | _, _ => base

/-- Pure mathematical evaluation of spec contracts (no overflow traps, no calls). -/
def evalSpecExpr (ρ : ConcEnv) : VirExpr → Val
  | .constI64 v => .int v
  | .constBool b => .bool b
  | .var id _ => ρ id
  | .checkedNeg e => match evalSpecExpr ρ e with | .int v => .int (-v) | _ => .int 0
  | .boolNot e => match evalSpecExpr ρ e with | .bool b => .bool (!b) | _ => .bool false
  | .checkedAdd l r => match evalSpecExpr ρ l, evalSpecExpr ρ r with | .int a, .int b => .int (a + b) | _, _ => .int 0
  | .checkedSub l r => match evalSpecExpr ρ l, evalSpecExpr ρ r with | .int a, .int b => .int (a - b) | _, _ => .int 0
  | .checkedMul l r => match evalSpecExpr ρ l, evalSpecExpr ρ r with | .int a, .int b => .int (a * b) | _, _ => .int 0
  | .checkedTruncDiv l r => match evalSpecExpr ρ l, evalSpecExpr ρ r with | .int a, .int b => .int (truncDiv a b) | _, _ => .int 0
  | .checkedTruncMod l r => match evalSpecExpr ρ l, evalSpecExpr ρ r with | .int a, .int b => .int (truncMod a b) | _, _ => .int 0
  | .eq l r => .bool (decide (evalSpecExpr ρ l = evalSpecExpr ρ r))
  | .ne l r => .bool (decide (evalSpecExpr ρ l ≠ evalSpecExpr ρ r))
  | .lt l r => match evalSpecExpr ρ l, evalSpecExpr ρ r with | .int a, .int b => .bool (decide (a < b)) | _, _ => .bool false
  | .le l r => match evalSpecExpr ρ l, evalSpecExpr ρ r with | .int a, .int b => .bool (decide (a ≤ b)) | _, _ => .bool false
  | .gt l r => match evalSpecExpr ρ l, evalSpecExpr ρ r with | .int a, .int b => .bool (decide (a > b)) | _, _ => .bool false
  | .ge l r => match evalSpecExpr ρ l, evalSpecExpr ρ r with | .int a, .int b => .bool (decide (a ≥ b)) | _, _ => .bool false
  | .shortAnd l r => match evalSpecExpr ρ l with | .bool false => .bool false | .bool true => evalSpecExpr ρ r | _ => .bool false
  | .shortOr l r => match evalSpecExpr ρ l with | .bool true => .bool true | .bool false => evalSpecExpr ρ r | _ => .bool false
  | .implies l r => match evalSpecExpr ρ l with | .bool false => .bool true | .bool true => evalSpecExpr ρ r | _ => .bool false
  | .select c t e _ => match evalSpecExpr ρ c with | .bool true => evalSpecExpr ρ t | .bool false => evalSpecExpr ρ e | _ => .int 0
  | .call _ _ _ => .int 0

-- Concrete checked evaluation of Typed VIR expressions (`none` = runtime trap).
mutual
def evalExpr (oracle : CallOracle) (ρ : ConcEnv) : VirExpr → Option Val
  | .constI64 v => if inBounds v then some (.int v) else none
  | .constBool b => some (.bool b)
  | .var id _ => some (ρ id)
  | .checkedNeg e => do
      match ← evalExpr oracle ρ e with
      | .int v => if inBounds (-v) then some (.int (-v)) else none
      | _ => none
  | .boolNot e => do
      match ← evalExpr oracle ρ e with
      | .bool b => some (.bool (!b))
      | _ => none
  | .checkedAdd l r => do
      match ← evalExpr oracle ρ l, ← evalExpr oracle ρ r with
      | .int a, .int b => if inBounds (a + b) then some (.int (a + b)) else none
      | _, _ => none
  | .checkedSub l r => do
      match ← evalExpr oracle ρ l, ← evalExpr oracle ρ r with
      | .int a, .int b => if inBounds (a - b) then some (.int (a - b)) else none
      | _, _ => none
  | .checkedMul l r => do
      match ← evalExpr oracle ρ l, ← evalExpr oracle ρ r with
      | .int a, .int b => if inBounds (a * b) then some (.int (a * b)) else none
      | _, _ => none
  | .checkedTruncDiv l r => do
      match ← evalExpr oracle ρ l, ← evalExpr oracle ρ r with
      | .int a, .int b => if divSafe a b then some (.int (truncDiv a b)) else none
      | _, _ => none
  | .checkedTruncMod l r => do
      match ← evalExpr oracle ρ l, ← evalExpr oracle ρ r with
      | .int a, .int b => if divSafe a b then some (.int (truncMod a b)) else none
      | _, _ => none
  | .eq l r => do
      let lv ← evalExpr oracle ρ l
      let rv ← evalExpr oracle ρ r
      some (.bool (decide (lv = rv)))
  | .ne l r => do
      let lv ← evalExpr oracle ρ l
      let rv ← evalExpr oracle ρ r
      some (.bool (decide (lv ≠ rv)))
  | .lt l r => do
      match ← evalExpr oracle ρ l, ← evalExpr oracle ρ r with
      | .int a, .int b => some (.bool (decide (a < b)))
      | _, _ => none
  | .le l r => do
      match ← evalExpr oracle ρ l, ← evalExpr oracle ρ r with
      | .int a, .int b => some (.bool (decide (a ≤ b)))
      | _, _ => none
  | .gt l r => do
      match ← evalExpr oracle ρ l, ← evalExpr oracle ρ r with
      | .int a, .int b => some (.bool (decide (a > b)))
      | _, _ => none
  | .ge l r => do
      match ← evalExpr oracle ρ l, ← evalExpr oracle ρ r with
      | .int a, .int b => some (.bool (decide (a ≥ b)))
      | _, _ => none
  | .shortAnd l r => do
      match ← evalExpr oracle ρ l with
      | .bool false => some (.bool false)
      | .bool true =>
          match ← evalExpr oracle ρ r with
          | .bool b => some (.bool b)
          | _ => none
      | _ => none
  | .shortOr l r => do
      match ← evalExpr oracle ρ l with
      | .bool true => some (.bool true)
      | .bool false =>
          match ← evalExpr oracle ρ r with
          | .bool b => some (.bool b)
          | _ => none
      | _ => none
  | .implies l r => do
      match ← evalExpr oracle ρ l with
      | .bool false => some (.bool true)
      | .bool true =>
          match ← evalExpr oracle ρ r with
          | .bool b => some (.bool b)
          | _ => none
      | _ => none
  | .select c t e _ => do
      match ← evalExpr oracle ρ c with
      | .bool true => evalExpr oracle ρ t
      | .bool false => evalExpr oracle ρ e
      | _ => none
  | .call callee args _ => do
      let argVals ← evalExprList oracle ρ args
      oracle callee argVals

def evalExprList (oracle : CallOracle) (ρ : ConcEnv) : List VirExpr → Option (List Val)
  | [] => some []
  | a :: rest => do
      let v ← evalExpr oracle ρ a
      let vs ← evalExprList oracle ρ rest
      some (v :: vs)
end

inductive StmtOutcome where
  | returned (v : Val)
  | fallthrough (ρ : ConcEnv)
  | trap

mutual
def evalStmt (oracle : CallOracle) (ρ : ConcEnv) : VirStmt → StmtOutcome
  | .bind id _ value =>
      match evalExpr oracle ρ value with
      | some v => .fallthrough (updateConcEnv ρ id v)
      | none => .trap
  | .discard value =>
      match evalExpr oracle ρ value with
      | some _ => .fallthrough ρ
      | none => .trap
  | .ret value =>
      match evalExpr oracle ρ value with
      | some v => .returned v
      | none => .trap
  | .branch cond thenBody elseBody =>
      match evalExpr oracle ρ cond with
      | some (.bool true) =>
          match evalStmts oracle ρ thenBody with
          | .returned v => .returned v
          | .fallthrough _ => .fallthrough ρ
          | .trap => .trap
      | some (.bool false) =>
          match evalStmts oracle ρ elseBody with
          | .returned v => .returned v
          | .fallthrough _ => .fallthrough ρ
          | .trap => .trap
      | _ => .trap

def evalStmts (oracle : CallOracle) (ρ : ConcEnv) : List VirStmt → StmtOutcome
  | [] => .fallthrough ρ
  | s :: rest =>
      match evalStmt oracle ρ s with
      | .returned v => .returned v
      | .trap => .trap
      | .fallthrough ρ' => evalStmts oracle ρ' rest
end

def defaultConcEnv : ConcEnv := fun _ => .int 0

def evalFn (oracle : CallOracle) (fn : VirFn) (args : List Val) : Option Val :=
  let initEnv := bindParamsConc fn.params args defaultConcEnv
  match evalStmts oracle initEnv fn.body with
  | .returned v => some v
  | _ => none

-- ============================================================================
-- 4. Static Well-Typedness Judgment (Enforced by VIR Lowering & Validator)
-- ============================================================================

abbrev TyEnv := SymbolId → VirType

def updateTyEnv (Γ : TyEnv) (id : SymbolId) (ty : VirType) : TyEnv :=
  fun x => if x = id then ty else Γ x

def bindParamsTy (params : List VirParam) (base : TyEnv) : TyEnv :=
  match params with
  | [] => base
  | p :: ps => updateTyEnv (bindParamsTy ps base) p.id p.ty

def envMatchesTypes (Γ : TyEnv) (ρ : ConcEnv) : Prop :=
  ∀ id, valHasType (ρ id) (Γ id)

inductive ExprTyped (specs : FnName → Option VirSpec) (Γ : TyEnv) : VirExpr → VirType → Prop
  | constI64 (v) : ExprTyped specs Γ (.constI64 v) .i64
  | constBool (b) : ExprTyped specs Γ (.constBool b) .bool
  | var (id) : ExprTyped specs Γ (.var id (Γ id)) (Γ id)
  | checkedNeg {e} : ExprTyped specs Γ e .i64 → ExprTyped specs Γ (.checkedNeg e) .i64
  | boolNot {e} : ExprTyped specs Γ e .bool → ExprTyped specs Γ (.boolNot e) .bool
  | checkedAdd {l r} : ExprTyped specs Γ l .i64 → ExprTyped specs Γ r .i64 → ExprTyped specs Γ (.checkedAdd l r) .i64
  | checkedSub {l r} : ExprTyped specs Γ l .i64 → ExprTyped specs Γ r .i64 → ExprTyped specs Γ (.checkedSub l r) .i64
  | checkedMul {l r} : ExprTyped specs Γ l .i64 → ExprTyped specs Γ r .i64 → ExprTyped specs Γ (.checkedMul l r) .i64
  | checkedTruncDiv {l r} : ExprTyped specs Γ l .i64 → ExprTyped specs Γ r .i64 → ExprTyped specs Γ (.checkedTruncDiv l r) .i64
  | checkedTruncMod {l r} : ExprTyped specs Γ l .i64 → ExprTyped specs Γ r .i64 → ExprTyped specs Γ (.checkedTruncMod l r) .i64
  | eq {l r t} : ExprTyped specs Γ l t → ExprTyped specs Γ r t → ExprTyped specs Γ (.eq l r) .bool
  | ne {l r t} : ExprTyped specs Γ l t → ExprTyped specs Γ r t → ExprTyped specs Γ (.ne l r) .bool
  | lt {l r} : ExprTyped specs Γ l .i64 → ExprTyped specs Γ r .i64 → ExprTyped specs Γ (.lt l r) .bool
  | le {l r} : ExprTyped specs Γ l .i64 → ExprTyped specs Γ r .i64 → ExprTyped specs Γ (.le l r) .bool
  | gt {l r} : ExprTyped specs Γ l .i64 → ExprTyped specs Γ r .i64 → ExprTyped specs Γ (.gt l r) .bool
  | ge {l r} : ExprTyped specs Γ l .i64 → ExprTyped specs Γ r .i64 → ExprTyped specs Γ (.ge l r) .bool
  | shortAnd {l r} : ExprTyped specs Γ l .bool → ExprTyped specs Γ r .bool → ExprTyped specs Γ (.shortAnd l r) .bool
  | shortOr {l r} : ExprTyped specs Γ l .bool → ExprTyped specs Γ r .bool → ExprTyped specs Γ (.shortOr l r) .bool
  | implies {l r} : ExprTyped specs Γ l .bool → ExprTyped specs Γ r .bool → ExprTyped specs Γ (.implies l r) .bool
  | select {c t e ty} :
      ExprTyped specs Γ c .bool → ExprTyped specs Γ t ty → ExprTyped specs Γ e ty →
      ExprTyped specs Γ (.select c t e ty) ty
  | call {callee sp args} :
      specs callee = some sp →
      args.length = sp.params.length →
      (∀ i (hi : i < args.length) (hp : i < sp.params.length),
        ExprTyped specs Γ args[i] sp.params[i].ty) →
      ExprTyped specs Γ (.call callee args sp.retTy) sp.retTy

inductive StmtsTyped (specs : FnName → Option VirSpec) (retTy : VirType) : TyEnv → List VirStmt → Prop
  | nil {Γ} : StmtsTyped specs retTy Γ []
  | bind {Γ id ty val rest} :
      ExprTyped specs Γ val ty →
      StmtsTyped specs retTy (updateTyEnv Γ id ty) rest →
      StmtsTyped specs retTy Γ (.bind id ty val :: rest)
  | discard {Γ val ty rest} :
      ExprTyped specs Γ val ty →
      StmtsTyped specs retTy Γ rest →
      StmtsTyped specs retTy Γ (.discard val :: rest)
  | branch {Γ cond tb eb rest} :
      ExprTyped specs Γ cond .bool →
      StmtsTyped specs retTy Γ tb →
      StmtsTyped specs retTy Γ eb →
      StmtsTyped specs retTy Γ rest →
      StmtsTyped specs retTy Γ (.branch cond tb eb :: rest)
  | ret {Γ val rest} :
      ExprTyped specs Γ val retTy →
      StmtsTyped specs retTy Γ (.ret val :: rest)

-- ============================================================================
-- 5. Actual Symbolic Execution & VC Generation Algorithm
-- ============================================================================

abbrev SymEnv := SymbolId → SmtTerm

def updateSymEnv (σ : SymEnv) (id : SymbolId) (t : SmtTerm) : SymEnv :=
  fun x => if x = id then t else σ x

def bindParamsSym (params : List VirParam) (args : List SmtTerm) (base : SymEnv) : SymEnv :=
  match params, args with
  | p :: ps, a :: as => updateSymEnv (bindParamsSym ps as base) p.id a
  | _, _ => base

def encodeSpecExpr (σ : SymEnv) : VirExpr → SmtTerm
  | .constI64 v => .intLit v
  | .constBool b => .boolLit b
  | .var id _ => σ id
  | .checkedNeg e => .neg (encodeSpecExpr σ e)
  | .boolNot e => .not (encodeSpecExpr σ e)
  | .checkedAdd l r => .add (encodeSpecExpr σ l) (encodeSpecExpr σ r)
  | .checkedSub l r => .sub (encodeSpecExpr σ l) (encodeSpecExpr σ r)
  | .checkedMul l r => .mul (encodeSpecExpr σ l) (encodeSpecExpr σ r)
  | .checkedTruncDiv l r => .truncDiv (encodeSpecExpr σ l) (encodeSpecExpr σ r)
  | .checkedTruncMod l r => .truncMod (encodeSpecExpr σ l) (encodeSpecExpr σ r)
  | .eq l r => .eq (encodeSpecExpr σ l) (encodeSpecExpr σ r)
  | .ne l r => .ne (encodeSpecExpr σ l) (encodeSpecExpr σ r)
  | .lt l r => .lt (encodeSpecExpr σ l) (encodeSpecExpr σ r)
  | .le l r => .le (encodeSpecExpr σ l) (encodeSpecExpr σ r)
  | .gt l r => .gt (encodeSpecExpr σ l) (encodeSpecExpr σ r)
  | .ge l r => .ge (encodeSpecExpr σ l) (encodeSpecExpr σ r)
  | .shortAnd l r => .and (encodeSpecExpr σ l) (encodeSpecExpr σ r)
  | .shortOr l r => .or (encodeSpecExpr σ l) (encodeSpecExpr σ r)
  | .implies l r => .imp (encodeSpecExpr σ l) (encodeSpecExpr σ r)
  | .select c t e _ => .ite (encodeSpecExpr σ c) (encodeSpecExpr σ t) (encodeSpecExpr σ e)
  | .call _ _ _ => .intLit 0

structure SafetyVC where
  goal : SmtTerm
  assumsBefore : List SmtTerm
  pathCondsBefore : List SmtTerm

structure SymExprOut where
  term : SmtTerm
  nextCounter : CallId
  newAssums : List SmtTerm
  vcs : List SafetyVC

structure SymArgsOut where
  terms : List SmtTerm
  nextCounter : CallId
  newAssums : List SmtTerm
  vcs : List SafetyVC

def guardVCs (g : SmtTerm) (vcs : List SafetyVC) : List SafetyVC :=
  vcs.map fun vc => { vc with goal := .imp g vc.goal }

def guardTerms (g : SmtTerm) (ts : List SmtTerm) : List SmtTerm :=
  ts.map fun t => .imp g t

mutual
def symExecExpr (specs : FnName → Option VirSpec) (σ : SymEnv) (c : CallId)
    (assums : List SmtTerm) : VirExpr → SymExprOut
  | .constI64 v =>
      let t := SmtTerm.intLit v
      { term := t, nextCounter := c, newAssums := [],
        vcs := [{ goal := .inBoundsTerm t, assumsBefore := assums, pathCondsBefore := [] }] }
  | .constBool b =>
      { term := .boolLit b, nextCounter := c, newAssums := [], vcs := [] }
  | .var id _ =>
      { term := σ id, nextCounter := c, newAssums := [], vcs := [] }
  | .checkedNeg e =>
      let o := symExecExpr specs σ c assums e
      let res := SmtTerm.neg o.term
      { term := res, nextCounter := o.nextCounter, newAssums := o.newAssums,
        vcs := o.vcs ++ [{ goal := .inBoundsTerm res, assumsBefore := assums ++ o.newAssums, pathCondsBefore := [] }] }
  | .boolNot e =>
      let o := symExecExpr specs σ c assums e
      { term := .not o.term, nextCounter := o.nextCounter, newAssums := o.newAssums, vcs := o.vcs }
  | .checkedAdd l r =>
      let ol := symExecExpr specs σ c assums l
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      let res := SmtTerm.add ol.term or_.term
      let allNew := ol.newAssums ++ or_.newAssums
      { term := res, nextCounter := or_.nextCounter, newAssums := allNew,
        vcs := ol.vcs ++ or_.vcs ++ [{ goal := .inBoundsTerm res, assumsBefore := assums ++ allNew, pathCondsBefore := [] }] }
  | .checkedSub l r =>
      let ol := symExecExpr specs σ c assums l
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      let res := SmtTerm.sub ol.term or_.term
      let allNew := ol.newAssums ++ or_.newAssums
      { term := res, nextCounter := or_.nextCounter, newAssums := allNew,
        vcs := ol.vcs ++ or_.vcs ++ [{ goal := .inBoundsTerm res, assumsBefore := assums ++ allNew, pathCondsBefore := [] }] }
  | .checkedMul l r =>
      let ol := symExecExpr specs σ c assums l
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      let res := SmtTerm.mul ol.term or_.term
      let allNew := ol.newAssums ++ or_.newAssums
      { term := res, nextCounter := or_.nextCounter, newAssums := allNew,
        vcs := ol.vcs ++ or_.vcs ++ [{ goal := .inBoundsTerm res, assumsBefore := assums ++ allNew, pathCondsBefore := [] }] }
  | .checkedTruncDiv l r =>
      let ol := symExecExpr specs σ c assums l
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      let allNew := ol.newAssums ++ or_.newAssums
      { term := .truncDiv ol.term or_.term, nextCounter := or_.nextCounter, newAssums := allNew,
        vcs := ol.vcs ++ or_.vcs ++ [{ goal := .divSafeTerm ol.term or_.term, assumsBefore := assums ++ allNew, pathCondsBefore := [] }] }
  | .checkedTruncMod l r =>
      let ol := symExecExpr specs σ c assums l
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      let allNew := ol.newAssums ++ or_.newAssums
      { term := .truncMod ol.term or_.term, nextCounter := or_.nextCounter, newAssums := allNew,
        vcs := ol.vcs ++ or_.vcs ++ [{ goal := .divSafeTerm ol.term or_.term, assumsBefore := assums ++ allNew, pathCondsBefore := [] }] }
  | .eq l r =>
      let ol := symExecExpr specs σ c assums l
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      { term := .eq ol.term or_.term, nextCounter := or_.nextCounter,
        newAssums := ol.newAssums ++ or_.newAssums, vcs := ol.vcs ++ or_.vcs }
  | .ne l r =>
      let ol := symExecExpr specs σ c assums l
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      { term := .ne ol.term or_.term, nextCounter := or_.nextCounter,
        newAssums := ol.newAssums ++ or_.newAssums, vcs := ol.vcs ++ or_.vcs }
  | .lt l r =>
      let ol := symExecExpr specs σ c assums l
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      { term := .lt ol.term or_.term, nextCounter := or_.nextCounter,
        newAssums := ol.newAssums ++ or_.newAssums, vcs := ol.vcs ++ or_.vcs }
  | .le l r =>
      let ol := symExecExpr specs σ c assums l
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      { term := .le ol.term or_.term, nextCounter := or_.nextCounter,
        newAssums := ol.newAssums ++ or_.newAssums, vcs := ol.vcs ++ or_.vcs }
  | .gt l r =>
      let ol := symExecExpr specs σ c assums l
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      { term := .gt ol.term or_.term, nextCounter := or_.nextCounter,
        newAssums := ol.newAssums ++ or_.newAssums, vcs := ol.vcs ++ or_.vcs }
  | .ge l r =>
      let ol := symExecExpr specs σ c assums l
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      { term := .ge ol.term or_.term, nextCounter := or_.nextCounter,
        newAssums := ol.newAssums ++ or_.newAssums, vcs := ol.vcs ++ or_.vcs }
  | .shortAnd l r =>
      let ol := symExecExpr specs σ c assums l
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      { term := .and ol.term or_.term, nextCounter := or_.nextCounter,
        newAssums := ol.newAssums ++ guardTerms ol.term or_.newAssums,
        vcs := ol.vcs ++ guardVCs ol.term or_.vcs }
  | .shortOr l r =>
      let ol := symExecExpr specs σ c assums l
      let g := SmtTerm.not ol.term
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      { term := .or ol.term or_.term, nextCounter := or_.nextCounter,
        newAssums := ol.newAssums ++ guardTerms g or_.newAssums,
        vcs := ol.vcs ++ guardVCs g or_.vcs }
  | .implies l r =>
      let ol := symExecExpr specs σ c assums l
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      { term := .imp ol.term or_.term, nextCounter := or_.nextCounter,
        newAssums := ol.newAssums ++ guardTerms ol.term or_.newAssums,
        vcs := ol.vcs ++ guardVCs ol.term or_.vcs }
  | .select cond t e _ =>
      let oc := symExecExpr specs σ c assums cond
      let baseAssums := assums ++ oc.newAssums
      let ot := symExecExpr specs σ oc.nextCounter baseAssums t
      let oe := symExecExpr specs σ ot.nextCounter baseAssums e
      { term := .ite oc.term ot.term oe.term,
        nextCounter := oe.nextCounter,
        newAssums := oc.newAssums ++ guardTerms oc.term ot.newAssums ++ guardTerms (.not oc.term) oe.newAssums,
        vcs := oc.vcs ++ guardVCs oc.term ot.vcs ++ guardVCs (.not oc.term) oe.vcs }
  | .call callee args _ =>
      let oa := symExecArgs specs σ c assums args
      let preAssums := assums ++ oa.newAssums
      match specs callee with
      | none =>
          { term := .intLit 0, nextCounter := oa.nextCounter, newAssums := oa.newAssums,
            vcs := oa.vcs ++ [{ goal := .boolLit false, assumsBefore := preAssums, pathCondsBefore := [] }] }
      | some sp =>
          let calleeEnv := bindParamsSym sp.params oa.terms (fun _ => .intLit 0)
          let preVCs := sp.requires.map fun req =>
            { goal := encodeSpecExpr calleeEnv req, assumsBefore := preAssums, pathCondsBefore := [] }
          let nextC := oa.nextCounter + 1
          let fresh := SmtTerm.ident (.call nextC)
          let ensEnv := updateSymEnv calleeEnv RESULT_SYM_ID fresh
          let boundAssum := match sp.retTy with | .i64 => [.inBoundsTerm fresh] | .bool => []
          let ensAssums := sp.ensures.map fun ens => encodeSpecExpr ensEnv ens
          { term := fresh,
            nextCounter := nextC,
            newAssums := oa.newAssums ++ boundAssum ++ ensAssums,
            vcs := oa.vcs ++ preVCs }

def symExecArgs (specs : FnName → Option VirSpec) (σ : SymEnv) (c : CallId)
    (assums : List SmtTerm) : List VirExpr → SymArgsOut
  | [] => { terms := [], nextCounter := c, newAssums := [], vcs := [] }
  | a :: rest =>
      let oa := symExecExpr specs σ c assums a
      let or_ := symExecArgs specs σ oa.nextCounter (assums ++ oa.newAssums) rest
      { terms := oa.term :: or_.terms,
        nextCounter := or_.nextCounter,
        newAssums := oa.newAssums ++ or_.newAssums,
        vcs := oa.vcs ++ or_.vcs }
end

structure ExecPath where
  pathConds : List SmtTerm
  assums : List SmtTerm
  safetyVCs : List SafetyVC
  outEnv : SymEnv
  retTerm : Option SmtTerm
  nextCounter : CallId

def stampPathConds (pcs : List SmtTerm) (vcs : List SafetyVC) : List SafetyVC :=
  vcs.map fun vc => { vc with pathCondsBefore := pcs }

def symExecStmts (specs : FnName → Option VirSpec) (σ : SymEnv) (c : CallId)
    (pcs assums : List SmtTerm) (vcs : List SafetyVC) : List VirStmt → List ExecPath
  | [] => [{ pathConds := pcs, assums := assums, safetyVCs := vcs, outEnv := σ, retTerm := none, nextCounter := c }]
  | .bind id _ val :: rest =>
      let o := symExecExpr specs σ c assums val
      let vcs' := vcs ++ stampPathConds pcs o.vcs
      symExecStmts specs (updateSymEnv σ id o.term) o.nextCounter pcs (assums ++ o.newAssums) vcs' rest
  | .discard val :: rest =>
      let o := symExecExpr specs σ c assums val
      let vcs' := vcs ++ stampPathConds pcs o.vcs
      symExecStmts specs σ o.nextCounter pcs (assums ++ o.newAssums) vcs' rest
  | .ret val :: _ =>
      let o := symExecExpr specs σ c assums val
      let vcs' := vcs ++ stampPathConds pcs o.vcs
      [{ pathConds := pcs, assums := assums ++ o.newAssums, safetyVCs := vcs',
         outEnv := σ, retTerm := some o.term, nextCounter := o.nextCounter }]
  | .branch cond tb eb :: rest =>
      let oc := symExecExpr specs σ c assums cond
      let baseVCs := vcs ++ stampPathConds pcs oc.vcs
      let baseAssums := assums ++ oc.newAssums
      let thenPaths := symExecStmts specs σ oc.nextCounter (pcs ++ [oc.term]) baseAssums baseVCs tb
      let thenFinished := thenPaths.flatMap fun p =>
        match p.retTerm with
        | some _ => [p]
        | none => symExecStmts specs σ p.nextCounter p.pathConds p.assums p.safetyVCs rest
      let elsePaths := symExecStmts specs σ oc.nextCounter (pcs ++ [.not oc.term]) baseAssums baseVCs eb
      let elseFinished := elsePaths.flatMap fun p =>
        match p.retTerm with
        | some _ => [p]
        | none => symExecStmts specs σ p.nextCounter p.pathConds p.assums p.safetyVCs rest
      thenFinished ++ elseFinished

structure VerificationObligation where
  premises : List SmtTerm
  goal : SmtTerm

def ObligationValid (ob : VerificationObligation) : Prop :=
  ∀ μ : SmtVal, holdsAll μ ob.premises → holdsFormula μ ob.goal

def paramSymEnv : SymEnv := fun id => SmtTerm.ident (.sym id)

def paramBoundAssums (params : List VirParam) : List SmtTerm :=
  params.flatMap fun p =>
    match p.ty with
    | .i64 => [.inBoundsTerm (.ident (.sym p.id))]
    | .bool => []

def generateFunctionVCs (specs : FnName → Option VirSpec) (fn : VirFn) : List VerificationObligation :=
  let baseAssums := paramBoundAssums fn.params
  let specPres := fn.requires.map (encodeSpecExpr paramSymEnv)
  let rootAssums := baseAssums ++ specPres
  let paths := symExecStmts specs paramSymEnv 0 [] [] [] fn.body
  paths.flatMap fun p =>
    let safetyObs := p.safetyVCs.map fun sv =>
      { premises := rootAssums ++ sv.pathCondsBefore ++ sv.assumsBefore, goal := sv.goal }
    let postObs := match p.retTerm with
      | none => [{ premises := rootAssums ++ p.pathConds ++ p.assums, goal := .boolLit false }]
      | some rt =>
          let ensEnv := updateSymEnv paramSymEnv RESULT_SYM_ID rt
          fn.ensures.map fun ens =>
            { premises := rootAssums ++ p.pathConds ++ p.assums, goal := encodeSpecExpr ensEnv ens }
    safetyObs ++ postObs

def AllFunctionVCsValid (specs : FnName → Option VirSpec) (fn : VirFn) : Prop :=
  ∀ ob, ob ∈ generateFunctionVCs specs fn → ObligationValid ob

-- ============================================================================
-- 6. Modular Callee Contract Soundness & Freshness Lemmas
-- ============================================================================

def SpecPrecondsHold (sp : VirSpec) (args : List Val) : Prop :=
  let env := bindParamsConc sp.params args defaultConcEnv
  ∀ req, req ∈ sp.requires → evalSpecExpr env req = Val.bool true

def SpecPostcondsHold (sp : VirSpec) (args : List Val) (ret : Val) : Prop :=
  let env := updateConcEnv (bindParamsConc sp.params args defaultConcEnv) RESULT_SYM_ID ret
  ∀ ens, ens ∈ sp.ensures → evalSpecExpr env ens = Val.bool true

def ContractsSound (specs : FnName → Option VirSpec) (oracle : CallOracle) : Prop :=
  ∀ name sp args,
    specs name = some sp →
    args.length = sp.params.length →
    (∀ i (hi : i < args.length) (hp : i < sp.params.length), valHasType args[i] sp.params[i].ty) →
    SpecPrecondsHold sp args →
    ∃ r, oracle name args = some r ∧ valHasType r sp.retTy ∧ SpecPostcondsHold sp args r

theorem encodeSpecExpr_correct (μ : SmtVal) (σ : SymEnv) (ρ : ConcEnv)
    (hmatch : ∀ id, evalSmtTerm μ (σ id) = ρ id) :
    ∀ e : VirExpr, evalSmtTerm μ (encodeSpecExpr σ e) = evalSpecExpr ρ e
  | .constI64 _ => rfl
  | .constBool _ => rfl
  | .var id _ => hmatch id
  | .checkedNeg e => by simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr, encodeSpecExpr_correct μ σ ρ hmatch e]
  | .boolNot e => by simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr, encodeSpecExpr_correct μ σ ρ hmatch e]
  | .checkedAdd l r => by
      simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr,
            encodeSpecExpr_correct μ σ ρ hmatch l, encodeSpecExpr_correct μ σ ρ hmatch r]
  | .checkedSub l r => by
      simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr,
            encodeSpecExpr_correct μ σ ρ hmatch l, encodeSpecExpr_correct μ σ ρ hmatch r]
  | .checkedMul l r => by
      simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr,
            encodeSpecExpr_correct μ σ ρ hmatch l, encodeSpecExpr_correct μ σ ρ hmatch r]
  | .checkedTruncDiv l r => by
      simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr,
            encodeSpecExpr_correct μ σ ρ hmatch l, encodeSpecExpr_correct μ σ ρ hmatch r]
  | .checkedTruncMod l r => by
      simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr,
            encodeSpecExpr_correct μ σ ρ hmatch l, encodeSpecExpr_correct μ σ ρ hmatch r]
  | .eq l r => by
      simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr,
            encodeSpecExpr_correct μ σ ρ hmatch l, encodeSpecExpr_correct μ σ ρ hmatch r]
  | .ne l r => by
      simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr,
            encodeSpecExpr_correct μ σ ρ hmatch l, encodeSpecExpr_correct μ σ ρ hmatch r]
  | .lt l r => by
      simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr,
            encodeSpecExpr_correct μ σ ρ hmatch l, encodeSpecExpr_correct μ σ ρ hmatch r]
  | .le l r => by
      simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr,
            encodeSpecExpr_correct μ σ ρ hmatch l, encodeSpecExpr_correct μ σ ρ hmatch r]
  | .gt l r => by
      simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr,
            encodeSpecExpr_correct μ σ ρ hmatch l, encodeSpecExpr_correct μ σ ρ hmatch r]
  | .ge l r => by
      simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr,
            encodeSpecExpr_correct μ σ ρ hmatch l, encodeSpecExpr_correct μ σ ρ hmatch r]
  | .shortAnd l r => by
      simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr,
            encodeSpecExpr_correct μ σ ρ hmatch l, encodeSpecExpr_correct μ σ ρ hmatch r]
  | .shortOr l r => by
      simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr,
            encodeSpecExpr_correct μ σ ρ hmatch l, encodeSpecExpr_correct μ σ ρ hmatch r]
  | .implies l r => by
      simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr,
            encodeSpecExpr_correct μ σ ρ hmatch l, encodeSpecExpr_correct μ σ ρ hmatch r]
  | .select c t e _ => by
      simp [encodeSpecExpr, evalSmtTerm, evalSpecExpr,
            encodeSpecExpr_correct μ σ ρ hmatch c,
            encodeSpecExpr_correct μ σ ρ hmatch t,
            encodeSpecExpr_correct μ σ ρ hmatch e]
  | .call _ _ _ => rfl

theorem encodeSpecExpr_fresh (b : CallId) (σ : SymEnv)
    (hσ : ∀ id, TermFreshAt b (σ id)) :
    ∀ e : VirExpr, TermFreshAt b (encodeSpecExpr σ e)
  | .constI64 _ => trivial
  | .constBool _ => trivial
  | .var id _ => hσ id
  | .checkedNeg e => encodeSpecExpr_fresh b σ hσ e
  | .boolNot e => encodeSpecExpr_fresh b σ hσ e
  | .checkedAdd l r => ⟨encodeSpecExpr_fresh b σ hσ l, encodeSpecExpr_fresh b σ hσ r⟩
  | .checkedSub l r => ⟨encodeSpecExpr_fresh b σ hσ l, encodeSpecExpr_fresh b σ hσ r⟩
  | .checkedMul l r => ⟨encodeSpecExpr_fresh b σ hσ l, encodeSpecExpr_fresh b σ hσ r⟩
  | .checkedTruncDiv l r => ⟨encodeSpecExpr_fresh b σ hσ l, encodeSpecExpr_fresh b σ hσ r⟩
  | .checkedTruncMod l r => ⟨encodeSpecExpr_fresh b σ hσ l, encodeSpecExpr_fresh b σ hσ r⟩
  | .eq l r => ⟨encodeSpecExpr_fresh b σ hσ l, encodeSpecExpr_fresh b σ hσ r⟩
  | .ne l r => ⟨encodeSpecExpr_fresh b σ hσ l, encodeSpecExpr_fresh b σ hσ r⟩
  | .lt l r => ⟨encodeSpecExpr_fresh b σ hσ l, encodeSpecExpr_fresh b σ hσ r⟩
  | .le l r => ⟨encodeSpecExpr_fresh b σ hσ l, encodeSpecExpr_fresh b σ hσ r⟩
  | .gt l r => ⟨encodeSpecExpr_fresh b σ hσ l, encodeSpecExpr_fresh b σ hσ r⟩
  | .ge l r => ⟨encodeSpecExpr_fresh b σ hσ l, encodeSpecExpr_fresh b σ hσ r⟩
  | .shortAnd l r => ⟨encodeSpecExpr_fresh b σ hσ l, encodeSpecExpr_fresh b σ hσ r⟩
  | .shortOr l r => ⟨encodeSpecExpr_fresh b σ hσ l, encodeSpecExpr_fresh b σ hσ r⟩
  | .implies l r => ⟨encodeSpecExpr_fresh b σ hσ l, encodeSpecExpr_fresh b σ hσ r⟩
  | .select c t e _ => ⟨encodeSpecExpr_fresh b σ hσ c, encodeSpecExpr_fresh b σ hσ t, encodeSpecExpr_fresh b σ hσ e⟩
  | .call _ _ _ => trivial

theorem bindParamsSym_fresh (b : CallId) (params : List VirParam) (args : List SmtTerm) (base : SymEnv)
    (hbase : ∀ id, TermFreshAt b (base id)) (hargs : ListFreshAt b args) :
    ∀ id, TermFreshAt b (bindParamsSym params args base id) := by
  induction params generalizing args with
  | nil =>
      intro id; cases args <;> exact hbase id
  | cons p ps ih =>
      cases args with
      | nil => exact hbase
      | cons a as =>
          intro id
          simp only [bindParamsSym, updateSymEnv]
          split
          · exact hargs a (List.mem_cons_self ..)
          · exact ih as (fun t ht => hargs t (List.mem_cons_of_mem _ ht)) id

theorem bindParams_match (μ : SmtVal) (params : List VirParam) (symArgs : List SmtTerm) (concArgs : List Val)
    (symBase : SymEnv) (concBase : ConcEnv)
    (hbase : ∀ id, evalSmtTerm μ (symBase id) = concBase id)
    (hargs : symArgs.map (evalSmtTerm μ) = concArgs) :
    ∀ id, evalSmtTerm μ (bindParamsSym params symArgs symBase id) =
          bindParamsConc params concArgs concBase id := by
  induction params generalizing symArgs concArgs with
  | nil =>
      intro id; cases symArgs <;> cases concArgs <;> simp [bindParamsSym, bindParamsConc, hbase]
  | cons p ps ih =>
      cases symArgs with
      | nil =>
          cases concArgs with
          | nil => intro id; simp [bindParamsSym, bindParamsConc, hbase]
          | cons _ _ => simp at hargs
      | cons sa sas =>
          cases concArgs with
          | nil => simp at hargs
          | cons ca cas =>
              simp at hargs
              intro id
              simp only [bindParamsSym, bindParamsConc, updateSymEnv, updateConcEnv]
              split
              · exact hargs.1
              · exact ih sas cas hargs.2 id

theorem listFreshAt_append {b : CallId} {xs ys : List SmtTerm}
    (hx : ListFreshAt b xs) (hy : ListFreshAt b ys) : ListFreshAt b (xs ++ ys) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hx t h
  · exact hy t h

theorem listFreshAt_mono {b₁ b₂ : CallId} {xs : List SmtTerm}
    (hle : b₁ ≤ b₂) (hx : ListFreshAt b₁ xs) : ListFreshAt b₂ xs :=
  fun t ht => termFreshAt_mono hle t (hx t ht)

theorem holdsAll_append {μ : SmtVal} {xs ys : List SmtTerm}
    (hx : holdsAll μ xs) (hy : holdsAll μ ys) : holdsAll μ (xs ++ ys) := by
  intro f hf
  rcases List.mem_append.mp hf with h | h
  · exact hx f h
  · exact hy f h

theorem guardTerms_fresh {b : CallId} {g : SmtTerm} {ts : List SmtTerm}
    (hg : TermFreshAt b g) (hts : ListFreshAt b ts) : ListFreshAt b (guardTerms g ts) := by
  intro t ht
  simp [guardTerms] at ht
  rcases ht with ⟨x, hx, rfl⟩
  exact ⟨hg, hts x hx⟩

mutual
theorem symExecExpr_fresh (specs : FnName → Option VirSpec) (σ : SymEnv) (c : CallId)
    (assums : List SmtTerm) (hσ : ∀ id, TermFreshAt c (σ id)) (e : VirExpr) :
    let o := symExecExpr specs σ c assums e
    c ≤ o.nextCounter ∧ TermFreshAt o.nextCounter o.term ∧ ListFreshAt o.nextCounter o.newAssums := by
  cases e with
  | constI64 _ => exact ⟨Nat.le_refl _, trivial, fun _ h => by cases h⟩
  | constBool _ => exact ⟨Nat.le_refl _, trivial, fun _ h => by cases h⟩
  | var id _ => exact ⟨Nat.le_refl _, hσ id, fun _ h => by cases h⟩
  | checkedNeg op =>
      have ih := symExecExpr_fresh specs σ c assums hσ op
      exact ⟨ih.1, ih.2.1, ih.2.2⟩
  | boolNot op =>
      have ih := symExecExpr_fresh specs σ c assums hσ op
      exact ⟨ih.1, ih.2.1, ih.2.2⟩
  | checkedAdd l r =>
      have ihl := symExecExpr_fresh specs σ c assums hσ l
      have ihr := symExecExpr_fresh specs σ (symExecExpr specs σ c assums l).nextCounter
        (assums ++ (symExecExpr specs σ c assums l).newAssums)
        (fun id => termFreshAt_mono ihl.1 _ (hσ id)) r
      exact ⟨Nat.le_trans ihl.1 ihr.1, ⟨termFreshAt_mono ihr.1 _ ihl.2.1, ihr.2.1⟩,
             listFreshAt_append (listFreshAt_mono ihr.1 ihl.2.2) ihr.2.2⟩
  | checkedSub l r =>
      have ihl := symExecExpr_fresh specs σ c assums hσ l
      have ihr := symExecExpr_fresh specs σ (symExecExpr specs σ c assums l).nextCounter
        (assums ++ (symExecExpr specs σ c assums l).newAssums)
        (fun id => termFreshAt_mono ihl.1 _ (hσ id)) r
      exact ⟨Nat.le_trans ihl.1 ihr.1, ⟨termFreshAt_mono ihr.1 _ ihl.2.1, ihr.2.1⟩,
             listFreshAt_append (listFreshAt_mono ihr.1 ihl.2.2) ihr.2.2⟩
  | checkedMul l r =>
      have ihl := symExecExpr_fresh specs σ c assums hσ l
      have ihr := symExecExpr_fresh specs σ (symExecExpr specs σ c assums l).nextCounter
        (assums ++ (symExecExpr specs σ c assums l).newAssums)
        (fun id => termFreshAt_mono ihl.1 _ (hσ id)) r
      exact ⟨Nat.le_trans ihl.1 ihr.1, ⟨termFreshAt_mono ihr.1 _ ihl.2.1, ihr.2.1⟩,
             listFreshAt_append (listFreshAt_mono ihr.1 ihl.2.2) ihr.2.2⟩
  | checkedTruncDiv l r =>
      have ihl := symExecExpr_fresh specs σ c assums hσ l
      have ihr := symExecExpr_fresh specs σ (symExecExpr specs σ c assums l).nextCounter
        (assums ++ (symExecExpr specs σ c assums l).newAssums)
        (fun id => termFreshAt_mono ihl.1 _ (hσ id)) r
      exact ⟨Nat.le_trans ihl.1 ihr.1, ⟨termFreshAt_mono ihr.1 _ ihl.2.1, ihr.2.1⟩,
             listFreshAt_append (listFreshAt_mono ihr.1 ihl.2.2) ihr.2.2⟩
  | checkedTruncMod l r =>
      have ihl := symExecExpr_fresh specs σ c assums hσ l
      have ihr := symExecExpr_fresh specs σ (symExecExpr specs σ c assums l).nextCounter
        (assums ++ (symExecExpr specs σ c assums l).newAssums)
        (fun id => termFreshAt_mono ihl.1 _ (hσ id)) r
      exact ⟨Nat.le_trans ihl.1 ihr.1, ⟨termFreshAt_mono ihr.1 _ ihl.2.1, ihr.2.1⟩,
             listFreshAt_append (listFreshAt_mono ihr.1 ihl.2.2) ihr.2.2⟩
  | eq l r =>
      have ihl := symExecExpr_fresh specs σ c assums hσ l
      have ihr := symExecExpr_fresh specs σ (symExecExpr specs σ c assums l).nextCounter
        (assums ++ (symExecExpr specs σ c assums l).newAssums)
        (fun id => termFreshAt_mono ihl.1 _ (hσ id)) r
      exact ⟨Nat.le_trans ihl.1 ihr.1, ⟨termFreshAt_mono ihr.1 _ ihl.2.1, ihr.2.1⟩,
             listFreshAt_append (listFreshAt_mono ihr.1 ihl.2.2) ihr.2.2⟩
  | ne l r =>
      have ihl := symExecExpr_fresh specs σ c assums hσ l
      have ihr := symExecExpr_fresh specs σ (symExecExpr specs σ c assums l).nextCounter
        (assums ++ (symExecExpr specs σ c assums l).newAssums)
        (fun id => termFreshAt_mono ihl.1 _ (hσ id)) r
      exact ⟨Nat.le_trans ihl.1 ihr.1, ⟨termFreshAt_mono ihr.1 _ ihl.2.1, ihr.2.1⟩,
             listFreshAt_append (listFreshAt_mono ihr.1 ihl.2.2) ihr.2.2⟩
  | lt l r =>
      have ihl := symExecExpr_fresh specs σ c assums hσ l
      have ihr := symExecExpr_fresh specs σ (symExecExpr specs σ c assums l).nextCounter
        (assums ++ (symExecExpr specs σ c assums l).newAssums)
        (fun id => termFreshAt_mono ihl.1 _ (hσ id)) r
      exact ⟨Nat.le_trans ihl.1 ihr.1, ⟨termFreshAt_mono ihr.1 _ ihl.2.1, ihr.2.1⟩,
             listFreshAt_append (listFreshAt_mono ihr.1 ihl.2.2) ihr.2.2⟩
  | le l r =>
      have ihl := symExecExpr_fresh specs σ c assums hσ l
      have ihr := symExecExpr_fresh specs σ (symExecExpr specs σ c assums l).nextCounter
        (assums ++ (symExecExpr specs σ c assums l).newAssums)
        (fun id => termFreshAt_mono ihl.1 _ (hσ id)) r
      exact ⟨Nat.le_trans ihl.1 ihr.1, ⟨termFreshAt_mono ihr.1 _ ihl.2.1, ihr.2.1⟩,
             listFreshAt_append (listFreshAt_mono ihr.1 ihl.2.2) ihr.2.2⟩
  | gt l r =>
      have ihl := symExecExpr_fresh specs σ c assums hσ l
      have ihr := symExecExpr_fresh specs σ (symExecExpr specs σ c assums l).nextCounter
        (assums ++ (symExecExpr specs σ c assums l).newAssums)
        (fun id => termFreshAt_mono ihl.1 _ (hσ id)) r
      exact ⟨Nat.le_trans ihl.1 ihr.1, ⟨termFreshAt_mono ihr.1 _ ihl.2.1, ihr.2.1⟩,
             listFreshAt_append (listFreshAt_mono ihr.1 ihl.2.2) ihr.2.2⟩
  | ge l r =>
      have ihl := symExecExpr_fresh specs σ c assums hσ l
      have ihr := symExecExpr_fresh specs σ (symExecExpr specs σ c assums l).nextCounter
        (assums ++ (symExecExpr specs σ c assums l).newAssums)
        (fun id => termFreshAt_mono ihl.1 _ (hσ id)) r
      exact ⟨Nat.le_trans ihl.1 ihr.1, ⟨termFreshAt_mono ihr.1 _ ihl.2.1, ihr.2.1⟩,
             listFreshAt_append (listFreshAt_mono ihr.1 ihl.2.2) ihr.2.2⟩
  | shortAnd l r =>
      have ihl := symExecExpr_fresh specs σ c assums hσ l
      have ihr := symExecExpr_fresh specs σ (symExecExpr specs σ c assums l).nextCounter
        (assums ++ (symExecExpr specs σ c assums l).newAssums)
        (fun id => termFreshAt_mono ihl.1 _ (hσ id)) r
      have htl := termFreshAt_mono ihr.1 _ ihl.2.1
      exact ⟨Nat.le_trans ihl.1 ihr.1, ⟨htl, ihr.2.1⟩,
             listFreshAt_append (listFreshAt_mono ihr.1 ihl.2.2) (guardTerms_fresh htl ihr.2.2)⟩
  | shortOr l r =>
      have ihl := symExecExpr_fresh specs σ c assums hσ l
      have ihr := symExecExpr_fresh specs σ (symExecExpr specs σ c assums l).nextCounter
        (assums ++ (symExecExpr specs σ c assums l).newAssums)
        (fun id => termFreshAt_mono ihl.1 _ (hσ id)) r
      have htl := termFreshAt_mono ihr.1 _ ihl.2.1
      exact ⟨Nat.le_trans ihl.1 ihr.1, ⟨htl, ihr.2.1⟩,
             listFreshAt_append (listFreshAt_mono ihr.1 ihl.2.2) (guardTerms_fresh htl ihr.2.2)⟩
  | implies l r =>
      have ihl := symExecExpr_fresh specs σ c assums hσ l
      have ihr := symExecExpr_fresh specs σ (symExecExpr specs σ c assums l).nextCounter
        (assums ++ (symExecExpr specs σ c assums l).newAssums)
        (fun id => termFreshAt_mono ihl.1 _ (hσ id)) r
      have htl := termFreshAt_mono ihr.1 _ ihl.2.1
      exact ⟨Nat.le_trans ihl.1 ihr.1, ⟨htl, ihr.2.1⟩,
             listFreshAt_append (listFreshAt_mono ihr.1 ihl.2.2) (guardTerms_fresh htl ihr.2.2)⟩
  | select cond t e _ =>
      have ihc := symExecExpr_fresh specs σ c assums hσ cond
      let oc := symExecExpr specs σ c assums cond
      have iht := symExecExpr_fresh specs σ oc.nextCounter (assums ++ oc.newAssums)
        (fun id => termFreshAt_mono ihc.1 _ (hσ id)) t
      let ot := symExecExpr specs σ oc.nextCounter (assums ++ oc.newAssums) t
      have ihe := symExecExpr_fresh specs σ ot.nextCounter (assums ++ oc.newAssums)
        (fun id => termFreshAt_mono (Nat.le_trans ihc.1 iht.1) _ (hσ id)) e
      have htc := termFreshAt_mono (Nat.le_trans iht.1 ihe.1) _ ihc.2.1
      have htt := termFreshAt_mono ihe.1 _ iht.2.1
      exact ⟨Nat.le_trans (Nat.le_trans ihc.1 iht.1) ihe.1,
             ⟨htc, htt, ihe.2.1⟩,
             listFreshAt_append
               (listFreshAt_append (listFreshAt_mono (Nat.le_trans iht.1 ihe.1) ihc.2.2)
                 (guardTerms_fresh htc (listFreshAt_mono ihe.1 iht.2.2)))
               (guardTerms_fresh htc ihe.2.2)⟩
  | call callee args _ =>
      have iha := symExecArgs_fresh specs σ c assums hσ args
      let oa := symExecArgs specs σ c assums args
      cases hsp : specs callee with
      | none =>
          simp only [symExecExpr, hsp]
          exact ⟨iha.1, trivial, iha.2.2⟩
      | some sp =>
          simp only [symExecExpr, hsp]
          have hstep : oa.nextCounter ≤ oa.nextCounter + 1 := Nat.le_succ _
          refine ⟨Nat.le_trans iha.1 hstep, Nat.le_refl _, ?_⟩
          apply listFreshAt_append
          · apply listFreshAt_append
            · exact listFreshAt_mono hstep iha.2.2
            · cases sp.retTy with
              | i64 => intro t ht; simp at ht; subst ht; exact Nat.le_refl _
              | bool => intro t ht; cases ht
          · intro t ht
            simp at ht
            rcases ht with ⟨ens, _, rfl⟩
            apply encodeSpecExpr_fresh
            intro id
            simp only [updateSymEnv]
            split
            · exact Nat.le_refl _
            · exact bindParamsSym_fresh (oa.nextCounter + 1) sp.params oa.terms (fun _ => .intLit 0)
                (fun _ => trivial) (listFreshAt_mono hstep iha.2.1) id

theorem symExecArgs_fresh (specs : FnName → Option VirSpec) (σ : SymEnv) (c : CallId)
    (assums : List SmtTerm) (hσ : ∀ id, TermFreshAt c (σ id)) :
    ∀ args : List VirExpr,
      let o := symExecArgs specs σ c assums args
      c ≤ o.nextCounter ∧ ListFreshAt o.nextCounter o.terms ∧ ListFreshAt o.nextCounter o.newAssums
  | [] => ⟨Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | a :: rest => by
      have iha := symExecExpr_fresh specs σ c assums hσ a
      let oa := symExecExpr specs σ c assums a
      have ihr := symExecArgs_fresh specs σ oa.nextCounter (assums ++ oa.newAssums)
        (fun id => termFreshAt_mono iha.1 _ (hσ id)) rest
      refine ⟨Nat.le_trans iha.1 ihr.1, ?_, listFreshAt_append (listFreshAt_mono ihr.1 iha.2.2) ihr.2.2⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact termFreshAt_mono ihr.1 _ iha.2.1
      · exact ihr.2.1 t hmem
end

-- ============================================================================
-- 7. Soundness of Expression Symbolic Execution (`symExecExpr_sound`)
-- ============================================================================

def VCsValidUnder (rootAssums pcs : List SmtTerm) (vcs : List SafetyVC) : Prop :=
  ∀ vc, vc ∈ vcs → ObligationValid { premises := rootAssums ++ pcs ++ vc.assumsBefore, goal := vc.goal }

theorem vcsValidUnder_append_left {r p : List SmtTerm} {v1 v2 : List SafetyVC}
    (h : VCsValidUnder r p (v1 ++ v2)) : VCsValidUnder r p v1 :=
  fun vc hmem => h vc (List.mem_append_left _ hmem)

theorem vcsValidUnder_append_right {r p : List SmtTerm} {v1 v2 : List SafetyVC}
    (h : VCsValidUnder r p (v1 ++ v2)) : VCsValidUnder r p v2 :=
  fun vc hmem => h vc (List.mem_append_right _ hmem)

theorem guardVCs_sound {r p : List SmtTerm} {g : SmtTerm} {vcs : List SafetyVC}
    (h : VCsValidUnder r p (guardVCs g vcs)) :
    VCsValidUnder r (p ++ [g]) vcs := by
  intro vc hmem μ hprem
  have hv := h { vc with goal := .imp g vc.goal } (List.mem_map.mpr ⟨vc, hmem, rfl⟩)
  have hbase : holdsAll μ (r ++ p ++ vc.assumsBefore) := by
    intro f hf
    apply hprem f
    rcases List.mem_append.mp hf with hrp | ha
    · rcases List.mem_append.mp hrp with hr | hp
      · exact List.mem_append_left _ (List.mem_append_left _ hr)
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hp))
    · exact List.mem_append_right _ ha
  have hg : holdsFormula μ g := by
    apply hprem g
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..)))
  have himp := hv μ hbase
  unfold holdsFormula at hg himp ⊢
  simp [evalSmtTerm, hg] at himp
  exact himp

theorem holdsAll_guardTerms_when_false {μ : SmtVal} {g : SmtTerm} {ts : List SmtTerm}
    (hg : evalSmtTerm μ g = Val.bool false) :
    holdsAll μ (guardTerms g ts) := by
  intro f hf
  simp [guardTerms] at hf
  rcases hf with ⟨t, _, rfl⟩
  unfold holdsFormula
  simp [evalSmtTerm, hg]

theorem holdsAll_guardTerms_when_true {μ : SmtVal} {g : SmtTerm} {ts : List SmtTerm}
    (hg : evalSmtTerm μ g = Val.bool true) (hts : holdsAll μ ts) :
    holdsAll μ (guardTerms g ts) := by
  intro f hf
  simp [guardTerms] at hf
  rcases hf with ⟨t, ht, rfl⟩
  have htv := hts t ht
  unfold holdsFormula at htv ⊢
  simp [evalSmtTerm, hg, htv]

theorem symExecArgs_terms_length (specs : FnName → Option VirSpec) (σ : SymEnv) (c : CallId)
    (assums : List SmtTerm) :
    ∀ args : List VirExpr, (symExecArgs specs σ c assums args).terms.length = args.length
  | [] => rfl
  | a :: rest => by
      simp [symExecArgs, symExecArgs_terms_length]

mutual
theorem symExecExpr_sound
    (specs : FnName → Option VirSpec) (oracle : CallOracle)
    (hcs : ContractsSound specs oracle)
    (Γ : TyEnv) (ρ : ConcEnv) (σ : SymEnv) (c : CallId)
    (rootAssums pcs assums : List SmtTerm) (μ : SmtVal)
    (hρΓ : envMatchesTypes Γ ρ)
    (hσρ : ∀ id, evalSmtTerm μ (σ id) = ρ id)
    (hσf : ∀ id, TermFreshAt c (σ id))
    (hrf : ListFreshAt c rootAssums)
    (hpf : ListFreshAt c pcs)
    (haf : ListFreshAt c assums)
    (hroot : holdsAll μ rootAssums)
    (hpcs : holdsAll μ pcs)
    (hass : holdsAll μ assums) :
    ∀ {e : VirExpr} {ty : VirType},
      ExprTyped specs Γ e ty →
      VCsValidUnder rootAssums pcs (symExecExpr specs σ c assums e).vcs →
      let o := symExecExpr specs σ c assums e
      ∃ μ' : SmtVal,
        AgreesUpTo c μ μ' ∧
        holdsAll μ' o.newAssums ∧
        evalExpr oracle ρ e = some (evalSmtTerm μ' o.term) ∧
        valHasType (evalSmtTerm μ' o.term) ty := by
  intro e ty hty hvcs
  cases hty with
  | constI64 v =>
      have hv := hvcs { goal := .inBoundsTerm (.intLit v), assumsBefore := assums, pathCondsBefore := [] }
        (List.mem_cons_self ..) μ (holdsAll_append (holdsAll_append hroot hpcs) hass)
      unfold holdsFormula at hv
      simp [evalSmtTerm] at hv
      refine ⟨μ, agreesUpTo_refl c μ, (fun _ h => by cases h), ?_, hv⟩
      simp [evalExpr, symExecExpr, evalSmtTerm, hv]
  | constBool b =>
      refine ⟨μ, agreesUpTo_refl c μ, (fun _ h => by cases h), ?_, trivial⟩
      simp [evalExpr, symExecExpr, evalSmtTerm]
  | var id =>
      refine ⟨μ, agreesUpTo_refl c μ, (fun _ h => by cases h), ?_, ?_⟩
      · simp [evalExpr, symExecExpr, hσρ id]
      · simpa [symExecExpr, hσρ id] using hρΓ id
  | checkedNeg he =>
      rename_i e_op
      have ih := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass he (vcsValidUnder_append_left hvcs)
      rcases ih with ⟨μ', hag, hna, heval, hvt⟩
      let o := symExecExpr specs σ c assums e_op
      have hv_neg := hvcs { goal := .inBoundsTerm (.neg o.term), assumsBefore := assums ++ o.newAssums, pathCondsBefore := [] }
        (List.mem_append_right _ (List.mem_cons_self ..)) μ'
        (holdsAll_append (holdsAll_append (holdsAll_agrees hag hrf hroot) (holdsAll_agrees hag hpf hpcs))
          (holdsAll_append (holdsAll_agrees hag haf hass) hna))
      cases hval : evalSmtTerm μ' o.term with
      | bool _ => simp [o, hval, valHasType] at hvt
      | int v =>
          unfold holdsFormula at hv_neg
          simp [evalSmtTerm, hval] at hv_neg
          refine ⟨μ', hag, hna, ?_, ?_⟩
          · simp [evalExpr, symExecExpr, heval, o, hval, evalSmtTerm, hv_neg]
          · simp [symExecExpr, evalSmtTerm, o, hval, valHasType, hv_neg]
  | boolNot he =>
      rename_i e_op
      have ih := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass he hvcs
      rcases ih with ⟨μ', hag, hna, heval, hvt⟩
      let o := symExecExpr specs σ c assums e_op
      cases hval : evalSmtTerm μ' o.term with
      | int _ => simp [o, hval, valHasType] at hvt
      | bool b =>
          refine ⟨μ', hag, hna, ?_, ?_⟩
          · simp [evalExpr, symExecExpr, heval, o, hval, evalSmtTerm]
          · simp [symExecExpr, evalSmtTerm, o, hval, valHasType]
  | checkedAdd hl hr =>
      rename_i l r
      have fl := symExecExpr_fresh specs σ c assums hσf l
      let ol := symExecExpr specs σ c assums l
      have ihl := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hl (vcsValidUnder_append_left (vcsValidUnder_append_left hvcs))
      rcases ihl with ⟨μ1, hag1, hna1, hev1, hvt1⟩
      have ihr := symExecExpr_sound specs oracle hcs Γ ρ σ ol.nextCounter rootAssums pcs
        (assums ++ ol.newAssums) μ1 hρΓ
        (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
        (fun id => termFreshAt_mono fl.1 _ (hσf id))
        (listFreshAt_mono fl.1 hrf) (listFreshAt_mono fl.1 hpf)
        (listFreshAt_append (listFreshAt_mono fl.1 haf) fl.2.2)
        (holdsAll_agrees hag1 hrf hroot) (holdsAll_agrees hag1 hpf hpcs)
        (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) hr
        (vcsValidUnder_append_right (vcsValidUnder_append_left hvcs))
      rcases ihr with ⟨μ2, hag2, hna2, hev2, hvt2⟩
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono fl.1 hag2)
      have hna1' := holdsAll_agrees hag2 fl.2.2 hna1
      have htl_eq := evalSmtTerm_agrees hag2 ol.term fl.2.1
      have hv_op := hvcs
        { goal := .inBoundsTerm (.add ol.term or_.term), assumsBefore := assums ++ (ol.newAssums ++ or_.newAssums), pathCondsBefore := [] }
        (List.mem_append_right _ (List.mem_cons_self ..)) μ2
        (holdsAll_append (holdsAll_append (holdsAll_agrees hag12 hrf hroot) (holdsAll_agrees hag12 hpf hpcs))
          (holdsAll_append (holdsAll_agrees hag12 haf hass) (holdsAll_append hna1' hna2)))
      cases hv1 : evalSmtTerm μ2 ol.term with
      | bool _ => simp [ol, htl_eq, hv1, valHasType] at hvt1
      | int a =>
          cases hv2 : evalSmtTerm μ2 or_.term with
          | bool _ => simp [or_, hv2, valHasType] at hvt2
          | int b =>
              unfold holdsFormula at hv_op
              simp [evalSmtTerm, hv1, hv2] at hv_op
              refine ⟨μ2, hag12, holdsAll_append hna1' hna2, ?_, ?_⟩
              · simp [evalExpr, symExecExpr, hev1, hev2, ol, or_, htl_eq, hv1, hv2, evalSmtTerm, hv_op]
              · simp [symExecExpr, evalSmtTerm, ol, or_, hv1, hv2, valHasType, hv_op]
  | checkedSub hl hr =>
      rename_i l r
      have fl := symExecExpr_fresh specs σ c assums hσf l
      let ol := symExecExpr specs σ c assums l
      have ihl := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hl (vcsValidUnder_append_left (vcsValidUnder_append_left hvcs))
      rcases ihl with ⟨μ1, hag1, hna1, hev1, hvt1⟩
      have ihr := symExecExpr_sound specs oracle hcs Γ ρ σ ol.nextCounter rootAssums pcs
        (assums ++ ol.newAssums) μ1 hρΓ
        (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
        (fun id => termFreshAt_mono fl.1 _ (hσf id))
        (listFreshAt_mono fl.1 hrf) (listFreshAt_mono fl.1 hpf)
        (listFreshAt_append (listFreshAt_mono fl.1 haf) fl.2.2)
        (holdsAll_agrees hag1 hrf hroot) (holdsAll_agrees hag1 hpf hpcs)
        (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) hr
        (vcsValidUnder_append_right (vcsValidUnder_append_left hvcs))
      rcases ihr with ⟨μ2, hag2, hna2, hev2, hvt2⟩
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono fl.1 hag2)
      have hna1' := holdsAll_agrees hag2 fl.2.2 hna1
      have htl_eq := evalSmtTerm_agrees hag2 ol.term fl.2.1
      have hv_op := hvcs
        { goal := .inBoundsTerm (.sub ol.term or_.term), assumsBefore := assums ++ (ol.newAssums ++ or_.newAssums), pathCondsBefore := [] }
        (List.mem_append_right _ (List.mem_cons_self ..)) μ2
        (holdsAll_append (holdsAll_append (holdsAll_agrees hag12 hrf hroot) (holdsAll_agrees hag12 hpf hpcs))
          (holdsAll_append (holdsAll_agrees hag12 haf hass) (holdsAll_append hna1' hna2)))
      cases hv1 : evalSmtTerm μ2 ol.term with
      | bool _ => simp [ol, htl_eq, hv1, valHasType] at hvt1
      | int a =>
          cases hv2 : evalSmtTerm μ2 or_.term with
          | bool _ => simp [or_, hv2, valHasType] at hvt2
          | int b =>
              unfold holdsFormula at hv_op
              simp [evalSmtTerm, hv1, hv2] at hv_op
              refine ⟨μ2, hag12, holdsAll_append hna1' hna2, ?_, ?_⟩
              · simp [evalExpr, symExecExpr, hev1, hev2, ol, or_, htl_eq, hv1, hv2, evalSmtTerm, hv_op]
              · simp [symExecExpr, evalSmtTerm, ol, or_, hv1, hv2, valHasType, hv_op]
  | checkedMul hl hr =>
      rename_i l r
      have fl := symExecExpr_fresh specs σ c assums hσf l
      let ol := symExecExpr specs σ c assums l
      have ihl := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hl (vcsValidUnder_append_left (vcsValidUnder_append_left hvcs))
      rcases ihl with ⟨μ1, hag1, hna1, hev1, hvt1⟩
      have ihr := symExecExpr_sound specs oracle hcs Γ ρ σ ol.nextCounter rootAssums pcs
        (assums ++ ol.newAssums) μ1 hρΓ
        (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
        (fun id => termFreshAt_mono fl.1 _ (hσf id))
        (listFreshAt_mono fl.1 hrf) (listFreshAt_mono fl.1 hpf)
        (listFreshAt_append (listFreshAt_mono fl.1 haf) fl.2.2)
        (holdsAll_agrees hag1 hrf hroot) (holdsAll_agrees hag1 hpf hpcs)
        (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) hr
        (vcsValidUnder_append_right (vcsValidUnder_append_left hvcs))
      rcases ihr with ⟨μ2, hag2, hna2, hev2, hvt2⟩
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono fl.1 hag2)
      have hna1' := holdsAll_agrees hag2 fl.2.2 hna1
      have htl_eq := evalSmtTerm_agrees hag2 ol.term fl.2.1
      have hv_op := hvcs
        { goal := .inBoundsTerm (.mul ol.term or_.term), assumsBefore := assums ++ (ol.newAssums ++ or_.newAssums), pathCondsBefore := [] }
        (List.mem_append_right _ (List.mem_cons_self ..)) μ2
        (holdsAll_append (holdsAll_append (holdsAll_agrees hag12 hrf hroot) (holdsAll_agrees hag12 hpf hpcs))
          (holdsAll_append (holdsAll_agrees hag12 haf hass) (holdsAll_append hna1' hna2)))
      cases hv1 : evalSmtTerm μ2 ol.term with
      | bool _ => simp [ol, htl_eq, hv1, valHasType] at hvt1
      | int a =>
          cases hv2 : evalSmtTerm μ2 or_.term with
          | bool _ => simp [or_, hv2, valHasType] at hvt2
          | int b =>
              unfold holdsFormula at hv_op
              simp [evalSmtTerm, hv1, hv2] at hv_op
              refine ⟨μ2, hag12, holdsAll_append hna1' hna2, ?_, ?_⟩
              · simp [evalExpr, symExecExpr, hev1, hev2, ol, or_, htl_eq, hv1, hv2, evalSmtTerm, hv_op]
              · simp [symExecExpr, evalSmtTerm, ol, or_, hv1, hv2, valHasType, hv_op]
  | checkedTruncDiv hl hr =>
      rename_i l r
      have fl := symExecExpr_fresh specs σ c assums hσf l
      let ol := symExecExpr specs σ c assums l
      have ihl := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hl (vcsValidUnder_append_left (vcsValidUnder_append_left hvcs))
      rcases ihl with ⟨μ1, hag1, hna1, hev1, hvt1⟩
      have ihr := symExecExpr_sound specs oracle hcs Γ ρ σ ol.nextCounter rootAssums pcs
        (assums ++ ol.newAssums) μ1 hρΓ
        (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
        (fun id => termFreshAt_mono fl.1 _ (hσf id))
        (listFreshAt_mono fl.1 hrf) (listFreshAt_mono fl.1 hpf)
        (listFreshAt_append (listFreshAt_mono fl.1 haf) fl.2.2)
        (holdsAll_agrees hag1 hrf hroot) (holdsAll_agrees hag1 hpf hpcs)
        (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) hr
        (vcsValidUnder_append_right (vcsValidUnder_append_left hvcs))
      rcases ihr with ⟨μ2, hag2, hna2, hev2, hvt2⟩
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono fl.1 hag2)
      have hna1' := holdsAll_agrees hag2 fl.2.2 hna1
      have htl_eq := evalSmtTerm_agrees hag2 ol.term fl.2.1
      have hv_op := hvcs
        { goal := .divSafeTerm ol.term or_.term, assumsBefore := assums ++ (ol.newAssums ++ or_.newAssums), pathCondsBefore := [] }
        (List.mem_append_right _ (List.mem_cons_self ..)) μ2
        (holdsAll_append (holdsAll_append (holdsAll_agrees hag12 hrf hroot) (holdsAll_agrees hag12 hpf hpcs))
          (holdsAll_append (holdsAll_agrees hag12 haf hass) (holdsAll_append hna1' hna2)))
      cases hv1 : evalSmtTerm μ2 ol.term with
      | bool _ => simp [ol, htl_eq, hv1, valHasType] at hvt1
      | int a =>
          cases hv2 : evalSmtTerm μ2 or_.term with
          | bool _ => simp [or_, hv2, valHasType] at hvt2
          | int b =>
              unfold holdsFormula at hv_op
              simp [evalSmtTerm, hv1, hv2] at hv_op
              simp [ol, htl_eq, hv1, valHasType] at hvt1
              have hdiv_bounds : inBounds (truncDiv a b) = true := by
                unfold inBounds at hvt1 ⊢
                rw [decide_eq_true_eq] at hvt1 ⊢
                simp only [I64_MIN, I64_MAX] at hvt1 ⊢
                simp only [divSafe, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
                           Bool.and_eq_false_iff, beq_eq_false_iff_ne, I64_MIN] at hv_op
                unfold truncDiv
                by_cases hb1 : b = 1
                · subst hb1; simp; exact hvt1
                · by_cases hbm1 : b = -1
                  · subst hbm1
                    have hne_min : a ≠ -(2^63 : Int) := by
                      rcases hv_op.2 with h | h
                      · exact h
                      · exact absurd rfl h
                    simp; omega
                  · have hbnat : 2 ≤ Int.natAbs b := by omega
                    have hq : Int.natAbs (Int.tdiv a b) ≤ 2^62 := by
                      rw [Int.natAbs_tdiv]
                      have ha_abs : Int.natAbs a ≤ 2^63 := by omega
                      exact Nat.le_trans (Nat.div_le_div_right ha_abs) (Nat.div_le_div_left hbnat (by decide))
                    omega
              refine ⟨μ2, hag12, holdsAll_append hna1' hna2, ?_, ?_⟩
              · simp [evalExpr, symExecExpr, hev1, hev2, ol, or_, htl_eq, hv1, hv2, evalSmtTerm, hv_op]
              · simp [symExecExpr, evalSmtTerm, ol, or_, hv1, hv2, valHasType, hdiv_bounds]
  | checkedTruncMod hl hr =>
      rename_i l r
      have fl := symExecExpr_fresh specs σ c assums hσf l
      let ol := symExecExpr specs σ c assums l
      have ihl := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hl (vcsValidUnder_append_left (vcsValidUnder_append_left hvcs))
      rcases ihl with ⟨μ1, hag1, hna1, hev1, hvt1⟩
      have ihr := symExecExpr_sound specs oracle hcs Γ ρ σ ol.nextCounter rootAssums pcs
        (assums ++ ol.newAssums) μ1 hρΓ
        (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
        (fun id => termFreshAt_mono fl.1 _ (hσf id))
        (listFreshAt_mono fl.1 hrf) (listFreshAt_mono fl.1 hpf)
        (listFreshAt_append (listFreshAt_mono fl.1 haf) fl.2.2)
        (holdsAll_agrees hag1 hrf hroot) (holdsAll_agrees hag1 hpf hpcs)
        (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) hr
        (vcsValidUnder_append_right (vcsValidUnder_append_left hvcs))
      rcases ihr with ⟨μ2, hag2, hna2, hev2, hvt2⟩
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono fl.1 hag2)
      have hna1' := holdsAll_agrees hag2 fl.2.2 hna1
      have htl_eq := evalSmtTerm_agrees hag2 ol.term fl.2.1
      have hv_op := hvcs
        { goal := .divSafeTerm ol.term or_.term, assumsBefore := assums ++ (ol.newAssums ++ or_.newAssums), pathCondsBefore := [] }
        (List.mem_append_right _ (List.mem_cons_self ..)) μ2
        (holdsAll_append (holdsAll_append (holdsAll_agrees hag12 hrf hroot) (holdsAll_agrees hag12 hpf hpcs))
          (holdsAll_append (holdsAll_agrees hag12 haf hass) (holdsAll_append hna1' hna2)))
      cases hv1 : evalSmtTerm μ2 ol.term with
      | bool _ => simp [ol, htl_eq, hv1, valHasType] at hvt1
      | int a =>
          cases hv2 : evalSmtTerm μ2 or_.term with
          | bool _ => simp [or_, hv2, valHasType] at hvt2
          | int b =>
              unfold holdsFormula at hv_op
              simp [evalSmtTerm, hv1, hv2] at hv_op
              simp [ol, htl_eq, hv1, valHasType] at hvt1
              simp [or_, hv2, valHasType] at hvt2
              have hmod_bounds : inBounds (truncMod a b) = true := by
                unfold inBounds at hvt1 hvt2 ⊢
                rw [decide_eq_true_eq] at hvt1 hvt2 ⊢
                simp only [I64_MIN, I64_MAX] at hvt1 hvt2 ⊢
                simp only [divSafe, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
                           Bool.and_eq_false_iff, beq_eq_false_iff_ne, I64_MIN] at hv_op
                unfold truncMod
                have hnat : Int.natAbs (Int.tmod a b) < Int.natAbs b := by
                  rw [Int.natAbs_tmod]
                  exact Nat.mod_lt _ (Int.natAbs_pos.mpr hv_op.1)
                have hble : Int.natAbs b ≤ 2^63 := by omega
                omega
              refine ⟨μ2, hag12, holdsAll_append hna1' hna2, ?_, ?_⟩
              · simp [evalExpr, symExecExpr, hev1, hev2, ol, or_, htl_eq, hv1, hv2, evalSmtTerm, hv_op]
              · simp [symExecExpr, evalSmtTerm, ol, or_, hv1, hv2, valHasType, hmod_bounds]
  | eq hl hr =>
      rename_i l r _
      have fl := symExecExpr_fresh specs σ c assums hσf l
      let ol := symExecExpr specs σ c assums l
      have ihl := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hl (vcsValidUnder_append_left hvcs)
      rcases ihl with ⟨μ1, hag1, hna1, hev1, _⟩
      have ihr := symExecExpr_sound specs oracle hcs Γ ρ σ ol.nextCounter rootAssums pcs
        (assums ++ ol.newAssums) μ1 hρΓ
        (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
        (fun id => termFreshAt_mono fl.1 _ (hσf id))
        (listFreshAt_mono fl.1 hrf) (listFreshAt_mono fl.1 hpf)
        (listFreshAt_append (listFreshAt_mono fl.1 haf) fl.2.2)
        (holdsAll_agrees hag1 hrf hroot) (holdsAll_agrees hag1 hpf hpcs)
        (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) hr (vcsValidUnder_append_right hvcs)
      rcases ihr with ⟨μ2, hag2, hna2, hev2, _⟩
      have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono fl.1 hag2)
      have htl_eq := evalSmtTerm_agrees hag2 ol.term fl.2.1
      refine ⟨μ2, hag12, holdsAll_append (holdsAll_agrees hag2 fl.2.2 hna1) hna2, ?_, ?_⟩
      · simp [evalExpr, symExecExpr, hev1, hev2, ol, htl_eq, evalSmtTerm]
      · simp [symExecExpr, evalSmtTerm, valHasType]
  | ne hl hr =>
      rename_i l r _
      have fl := symExecExpr_fresh specs σ c assums hσf l
      let ol := symExecExpr specs σ c assums l
      have ihl := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hl (vcsValidUnder_append_left hvcs)
      rcases ihl with ⟨μ1, hag1, hna1, hev1, _⟩
      have ihr := symExecExpr_sound specs oracle hcs Γ ρ σ ol.nextCounter rootAssums pcs
        (assums ++ ol.newAssums) μ1 hρΓ
        (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
        (fun id => termFreshAt_mono fl.1 _ (hσf id))
        (listFreshAt_mono fl.1 hrf) (listFreshAt_mono fl.1 hpf)
        (listFreshAt_append (listFreshAt_mono fl.1 haf) fl.2.2)
        (holdsAll_agrees hag1 hrf hroot) (holdsAll_agrees hag1 hpf hpcs)
        (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) hr (vcsValidUnder_append_right hvcs)
      rcases ihr with ⟨μ2, hag2, hna2, hev2, _⟩
      have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono fl.1 hag2)
      have htl_eq := evalSmtTerm_agrees hag2 ol.term fl.2.1
      refine ⟨μ2, hag12, holdsAll_append (holdsAll_agrees hag2 fl.2.2 hna1) hna2, ?_, ?_⟩
      · simp [evalExpr, symExecExpr, hev1, hev2, ol, htl_eq, evalSmtTerm]
      · simp [symExecExpr, evalSmtTerm, valHasType]
  | lt hl hr =>
      rename_i l r
      have fl := symExecExpr_fresh specs σ c assums hσf l
      let ol := symExecExpr specs σ c assums l
      have ihl := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hl (vcsValidUnder_append_left hvcs)
      rcases ihl with ⟨μ1, hag1, hna1, hev1, hvt1⟩
      have ihr := symExecExpr_sound specs oracle hcs Γ ρ σ ol.nextCounter rootAssums pcs
        (assums ++ ol.newAssums) μ1 hρΓ
        (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
        (fun id => termFreshAt_mono fl.1 _ (hσf id))
        (listFreshAt_mono fl.1 hrf) (listFreshAt_mono fl.1 hpf)
        (listFreshAt_append (listFreshAt_mono fl.1 haf) fl.2.2)
        (holdsAll_agrees hag1 hrf hroot) (holdsAll_agrees hag1 hpf hpcs)
        (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) hr (vcsValidUnder_append_right hvcs)
      rcases ihr with ⟨μ2, hag2, hna2, hev2, hvt2⟩
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono fl.1 hag2)
      have htl_eq := evalSmtTerm_agrees hag2 ol.term fl.2.1
      cases hv1 : evalSmtTerm μ2 ol.term with
      | bool _ => simp [ol, htl_eq, hv1, valHasType] at hvt1
      | int a =>
          cases hv2 : evalSmtTerm μ2 or_.term with
          | bool _ => simp [or_, hv2, valHasType] at hvt2
          | int b =>
              refine ⟨μ2, hag12, holdsAll_append (holdsAll_agrees hag2 fl.2.2 hna1) hna2, ?_, ?_⟩
              · simp [evalExpr, symExecExpr, hev1, hev2, ol, or_, htl_eq, hv1, hv2, evalSmtTerm]
              · simp [symExecExpr, evalSmtTerm, ol, or_, hv1, hv2, valHasType]
  | le hl hr =>
      rename_i l r
      have fl := symExecExpr_fresh specs σ c assums hσf l
      let ol := symExecExpr specs σ c assums l
      have ihl := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hl (vcsValidUnder_append_left hvcs)
      rcases ihl with ⟨μ1, hag1, hna1, hev1, hvt1⟩
      have ihr := symExecExpr_sound specs oracle hcs Γ ρ σ ol.nextCounter rootAssums pcs
        (assums ++ ol.newAssums) μ1 hρΓ
        (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
        (fun id => termFreshAt_mono fl.1 _ (hσf id))
        (listFreshAt_mono fl.1 hrf) (listFreshAt_mono fl.1 hpf)
        (listFreshAt_append (listFreshAt_mono fl.1 haf) fl.2.2)
        (holdsAll_agrees hag1 hrf hroot) (holdsAll_agrees hag1 hpf hpcs)
        (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) hr (vcsValidUnder_append_right hvcs)
      rcases ihr with ⟨μ2, hag2, hna2, hev2, hvt2⟩
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono fl.1 hag2)
      have htl_eq := evalSmtTerm_agrees hag2 ol.term fl.2.1
      cases hv1 : evalSmtTerm μ2 ol.term with
      | bool _ => simp [ol, htl_eq, hv1, valHasType] at hvt1
      | int a =>
          cases hv2 : evalSmtTerm μ2 or_.term with
          | bool _ => simp [or_, hv2, valHasType] at hvt2
          | int b =>
              refine ⟨μ2, hag12, holdsAll_append (holdsAll_agrees hag2 fl.2.2 hna1) hna2, ?_, ?_⟩
              · simp [evalExpr, symExecExpr, hev1, hev2, ol, or_, htl_eq, hv1, hv2, evalSmtTerm]
              · simp [symExecExpr, evalSmtTerm, ol, or_, hv1, hv2, valHasType]
  | gt hl hr =>
      rename_i l r
      have fl := symExecExpr_fresh specs σ c assums hσf l
      let ol := symExecExpr specs σ c assums l
      have ihl := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hl (vcsValidUnder_append_left hvcs)
      rcases ihl with ⟨μ1, hag1, hna1, hev1, hvt1⟩
      have ihr := symExecExpr_sound specs oracle hcs Γ ρ σ ol.nextCounter rootAssums pcs
        (assums ++ ol.newAssums) μ1 hρΓ
        (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
        (fun id => termFreshAt_mono fl.1 _ (hσf id))
        (listFreshAt_mono fl.1 hrf) (listFreshAt_mono fl.1 hpf)
        (listFreshAt_append (listFreshAt_mono fl.1 haf) fl.2.2)
        (holdsAll_agrees hag1 hrf hroot) (holdsAll_agrees hag1 hpf hpcs)
        (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) hr (vcsValidUnder_append_right hvcs)
      rcases ihr with ⟨μ2, hag2, hna2, hev2, hvt2⟩
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono fl.1 hag2)
      have htl_eq := evalSmtTerm_agrees hag2 ol.term fl.2.1
      cases hv1 : evalSmtTerm μ2 ol.term with
      | bool _ => simp [ol, htl_eq, hv1, valHasType] at hvt1
      | int a =>
          cases hv2 : evalSmtTerm μ2 or_.term with
          | bool _ => simp [or_, hv2, valHasType] at hvt2
          | int b =>
              refine ⟨μ2, hag12, holdsAll_append (holdsAll_agrees hag2 fl.2.2 hna1) hna2, ?_, ?_⟩
              · simp [evalExpr, symExecExpr, hev1, hev2, ol, or_, htl_eq, hv1, hv2, evalSmtTerm]
              · simp [symExecExpr, evalSmtTerm, ol, or_, hv1, hv2, valHasType]
  | ge hl hr =>
      rename_i l r
      have fl := symExecExpr_fresh specs σ c assums hσf l
      let ol := symExecExpr specs σ c assums l
      have ihl := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hl (vcsValidUnder_append_left hvcs)
      rcases ihl with ⟨μ1, hag1, hna1, hev1, hvt1⟩
      have ihr := symExecExpr_sound specs oracle hcs Γ ρ σ ol.nextCounter rootAssums pcs
        (assums ++ ol.newAssums) μ1 hρΓ
        (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
        (fun id => termFreshAt_mono fl.1 _ (hσf id))
        (listFreshAt_mono fl.1 hrf) (listFreshAt_mono fl.1 hpf)
        (listFreshAt_append (listFreshAt_mono fl.1 haf) fl.2.2)
        (holdsAll_agrees hag1 hrf hroot) (holdsAll_agrees hag1 hpf hpcs)
        (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) hr (vcsValidUnder_append_right hvcs)
      rcases ihr with ⟨μ2, hag2, hna2, hev2, hvt2⟩
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono fl.1 hag2)
      have htl_eq := evalSmtTerm_agrees hag2 ol.term fl.2.1
      cases hv1 : evalSmtTerm μ2 ol.term with
      | bool _ => simp [ol, htl_eq, hv1, valHasType] at hvt1
      | int a =>
          cases hv2 : evalSmtTerm μ2 or_.term with
          | bool _ => simp [or_, hv2, valHasType] at hvt2
          | int b =>
              refine ⟨μ2, hag12, holdsAll_append (holdsAll_agrees hag2 fl.2.2 hna1) hna2, ?_, ?_⟩
              · simp [evalExpr, symExecExpr, hev1, hev2, ol, or_, htl_eq, hv1, hv2, evalSmtTerm]
              · simp [symExecExpr, evalSmtTerm, ol, or_, hv1, hv2, valHasType]
  | shortAnd hl hr =>
      rename_i l r
      have fl := symExecExpr_fresh specs σ c assums hσf l
      let ol := symExecExpr specs σ c assums l
      have ihl := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hl (vcsValidUnder_append_left hvcs)
      rcases ihl with ⟨μ1, hag1, hna1, hev1, hvt1⟩
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      cases hv1 : evalSmtTerm μ1 ol.term with
      | int _ => simp [ol, hv1, valHasType] at hvt1
      | bool b1 =>
          cases b1 with
          | false =>
              refine ⟨μ1, hag1, holdsAll_append hna1 (holdsAll_guardTerms_when_false hv1), ?_, ?_⟩
              · simp [evalExpr, symExecExpr, hev1, ol, hv1, evalSmtTerm]
              · simp [symExecExpr, evalSmtTerm, ol, hv1, valHasType]
          | true =>
              have vcr := guardVCs_sound (vcsValidUnder_append_right hvcs)
              have ihr := symExecExpr_sound specs oracle hcs Γ ρ σ ol.nextCounter rootAssums
                (pcs ++ [ol.term]) (assums ++ ol.newAssums) μ1 hρΓ
                (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
                (fun id => termFreshAt_mono fl.1 _ (hσf id))
                (listFreshAt_mono fl.1 hrf)
                (listFreshAt_append (listFreshAt_mono fl.1 hpf) (fun t ht => by simp at ht; subst ht; exact fl.2.1))
                (listFreshAt_append (listFreshAt_mono fl.1 haf) fl.2.2)
                (holdsAll_agrees hag1 hrf hroot)
                (holdsAll_append (holdsAll_agrees hag1 hpf hpcs) (fun f hf => by simp at hf; subst hf; exact hv1))
                (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) hr vcr
              rcases ihr with ⟨μ2, hag2, hna2, hev2, hvt2⟩
              have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono fl.1 hag2)
              have hv1' : evalSmtTerm μ2 ol.term = Val.bool true :=
                (evalSmtTerm_agrees hag2 ol.term fl.2.1).symm.trans hv1
              cases hv2 : evalSmtTerm μ2 or_.term with
              | int _ => simp [or_, hv2, valHasType] at hvt2
              | bool b2 =>
                  refine ⟨μ2, hag12, holdsAll_append (holdsAll_agrees hag2 fl.2.2 hna1)
                    (holdsAll_guardTerms_when_true hv1' hna2), ?_, ?_⟩
                  · simp [evalExpr, symExecExpr, hev1, hev2, ol, or_, hv1, hv1', hv2, evalSmtTerm]
                  · simp [symExecExpr, evalSmtTerm, ol, or_, hv1', hv2, valHasType]
  | shortOr hl hr =>
      rename_i l r
      have fl := symExecExpr_fresh specs σ c assums hσf l
      let ol := symExecExpr specs σ c assums l
      have ihl := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hl (vcsValidUnder_append_left hvcs)
      rcases ihl with ⟨μ1, hag1, hna1, hev1, hvt1⟩
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      cases hv1 : evalSmtTerm μ1 ol.term with
      | int _ => simp [ol, hv1, valHasType] at hvt1
      | bool b1 =>
          cases b1 with
          | true =>
              have hnotf : evalSmtTerm μ1 (.not ol.term) = Val.bool false := by simp [evalSmtTerm, hv1]
              refine ⟨μ1, hag1, holdsAll_append hna1 (holdsAll_guardTerms_when_false hnotf), ?_, ?_⟩
              · simp [evalExpr, symExecExpr, hev1, ol, hv1, evalSmtTerm]
              · simp [symExecExpr, evalSmtTerm, ol, hv1, valHasType]
          | false =>
              have vcr := guardVCs_sound (vcsValidUnder_append_right hvcs)
              have hnott : evalSmtTerm μ1 (.not ol.term) = Val.bool true := by simp [evalSmtTerm, hv1]
              have ihr := symExecExpr_sound specs oracle hcs Γ ρ σ ol.nextCounter rootAssums
                (pcs ++ [.not ol.term]) (assums ++ ol.newAssums) μ1 hρΓ
                (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
                (fun id => termFreshAt_mono fl.1 _ (hσf id))
                (listFreshAt_mono fl.1 hrf)
                (listFreshAt_append (listFreshAt_mono fl.1 hpf) (fun t ht => by simp at ht; subst ht; exact fl.2.1))
                (listFreshAt_append (listFreshAt_mono fl.1 haf) fl.2.2)
                (holdsAll_agrees hag1 hrf hroot)
                (holdsAll_append (holdsAll_agrees hag1 hpf hpcs) (fun f hf => by simp at hf; subst hf; exact hnott))
                (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) hr vcr
              rcases ihr with ⟨μ2, hag2, hna2, hev2, hvt2⟩
              have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono fl.1 hag2)
              have hv1' : evalSmtTerm μ2 ol.term = Val.bool false :=
                (evalSmtTerm_agrees hag2 ol.term fl.2.1).symm.trans hv1
              have hnott' : evalSmtTerm μ2 (.not ol.term) = Val.bool true := by simp [evalSmtTerm, hv1']
              cases hv2 : evalSmtTerm μ2 or_.term with
              | int _ => simp [or_, hv2, valHasType] at hvt2
              | bool b2 =>
                  refine ⟨μ2, hag12, holdsAll_append (holdsAll_agrees hag2 fl.2.2 hna1)
                    (holdsAll_guardTerms_when_true hnott' hna2), ?_, ?_⟩
                  · simp [evalExpr, symExecExpr, hev1, hev2, ol, or_, hv1, hv1', hv2, evalSmtTerm]
                  · simp [symExecExpr, evalSmtTerm, ol, or_, hv1', hv2, valHasType]
  | implies hl hr =>
      rename_i l r
      have fl := symExecExpr_fresh specs σ c assums hσf l
      let ol := symExecExpr specs σ c assums l
      have ihl := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hl (vcsValidUnder_append_left hvcs)
      rcases ihl with ⟨μ1, hag1, hna1, hev1, hvt1⟩
      let or_ := symExecExpr specs σ ol.nextCounter (assums ++ ol.newAssums) r
      cases hv1 : evalSmtTerm μ1 ol.term with
      | int _ => simp [ol, hv1, valHasType] at hvt1
      | bool b1 =>
          cases b1 with
          | false =>
              refine ⟨μ1, hag1, holdsAll_append hna1 (holdsAll_guardTerms_when_false hv1), ?_, ?_⟩
              · simp [evalExpr, symExecExpr, hev1, ol, hv1, evalSmtTerm]
              · simp [symExecExpr, evalSmtTerm, ol, hv1, valHasType]
          | true =>
              have vcr := guardVCs_sound (vcsValidUnder_append_right hvcs)
              have ihr := symExecExpr_sound specs oracle hcs Γ ρ σ ol.nextCounter rootAssums
                (pcs ++ [ol.term]) (assums ++ ol.newAssums) μ1 hρΓ
                (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
                (fun id => termFreshAt_mono fl.1 _ (hσf id))
                (listFreshAt_mono fl.1 hrf)
                (listFreshAt_append (listFreshAt_mono fl.1 hpf) (fun t ht => by simp at ht; subst ht; exact fl.2.1))
                (listFreshAt_append (listFreshAt_mono fl.1 haf) fl.2.2)
                (holdsAll_agrees hag1 hrf hroot)
                (holdsAll_append (holdsAll_agrees hag1 hpf hpcs) (fun f hf => by simp at hf; subst hf; exact hv1))
                (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) hr vcr
              rcases ihr with ⟨μ2, hag2, hna2, hev2, hvt2⟩
              have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono fl.1 hag2)
              have hv1' : evalSmtTerm μ2 ol.term = Val.bool true :=
                (evalSmtTerm_agrees hag2 ol.term fl.2.1).symm.trans hv1
              cases hv2 : evalSmtTerm μ2 or_.term with
              | int _ => simp [or_, hv2, valHasType] at hvt2
              | bool b2 =>
                  refine ⟨μ2, hag12, holdsAll_append (holdsAll_agrees hag2 fl.2.2 hna1)
                    (holdsAll_guardTerms_when_true hv1' hna2), ?_, ?_⟩
                  · simp [evalExpr, symExecExpr, hev1, hev2, ol, or_, hv1, hv1', hv2, evalSmtTerm]
                  · simp [symExecExpr, evalSmtTerm, ol, or_, hv1', hv2, valHasType]
  | select hc ht he =>
      rename_i cond t e
      have fc := symExecExpr_fresh specs σ c assums hσf cond
      let oc := symExecExpr specs σ c assums cond
      have vcc := vcsValidUnder_append_left (vcsValidUnder_append_left hvcs)
      have vct := guardVCs_sound (vcsValidUnder_append_right (vcsValidUnder_append_left hvcs))
      have vce := guardVCs_sound (vcsValidUnder_append_right hvcs)
      have ihc := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hc vcc
      rcases ihc with ⟨μ1, hag1, hna1, hevc, hvtc⟩
      let ot := symExecExpr specs σ oc.nextCounter (assums ++ oc.newAssums) t
      have ft := symExecExpr_fresh specs σ oc.nextCounter (assums ++ oc.newAssums)
        (fun id => termFreshAt_mono fc.1 _ (hσf id)) t
      cases hvc : evalSmtTerm μ1 oc.term with
      | int _ => simp [oc, hvc, valHasType] at hvtc
      | bool bc =>
          cases bc with
          | true =>
              have iht := symExecExpr_sound specs oracle hcs Γ ρ σ oc.nextCounter rootAssums
                (pcs ++ [oc.term]) (assums ++ oc.newAssums) μ1 hρΓ
                (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
                (fun id => termFreshAt_mono fc.1 _ (hσf id))
                (listFreshAt_mono fc.1 hrf)
                (listFreshAt_append (listFreshAt_mono fc.1 hpf) (fun t ht => by simp at ht; subst ht; exact fc.2.1))
                (listFreshAt_append (listFreshAt_mono fc.1 haf) fc.2.2)
                (holdsAll_agrees hag1 hrf hroot)
                (holdsAll_append (holdsAll_agrees hag1 hpf hpcs) (fun f hf => by simp at hf; subst hf; exact hvc))
                (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) ht vct
              rcases iht with ⟨μ2, hag2, hna2, hevt, hvtt⟩
              have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono fc.1 hag2)
              have hvc' : evalSmtTerm μ2 oc.term = Val.bool true :=
                (evalSmtTerm_agrees hag2 oc.term fc.2.1).symm.trans hvc
              have hnotf : evalSmtTerm μ2 (.not oc.term) = Val.bool false := by simp [evalSmtTerm, hvc']
              refine ⟨μ2, hag12, holdsAll_append
                (holdsAll_append (holdsAll_agrees hag2 fc.2.2 hna1) (holdsAll_guardTerms_when_true hvc' hna2))
                (holdsAll_guardTerms_when_false hnotf), ?_, ?_⟩
              · simp [evalExpr, symExecExpr, hevc, oc, hvc, hvc', hevt, evalSmtTerm]
              · simpa [symExecExpr, evalSmtTerm, oc, hvc'] using hvtt
          | false =>
              have hnott : evalSmtTerm μ1 (.not oc.term) = Val.bool true := by simp [evalSmtTerm, hvc]
              have ihe := symExecExpr_sound specs oracle hcs Γ ρ σ ot.nextCounter rootAssums
                (pcs ++ [.not oc.term]) (assums ++ oc.newAssums) μ1 hρΓ
                (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
                (fun id => termFreshAt_mono (Nat.le_trans fc.1 ft.1) _ (hσf id))
                (listFreshAt_mono (Nat.le_trans fc.1 ft.1) hrf)
                (listFreshAt_append (listFreshAt_mono (Nat.le_trans fc.1 ft.1) hpf)
                  (fun t ht => by simp at ht; subst ht; exact termFreshAt_mono ft.1 _ fc.2.1))
                (listFreshAt_append (listFreshAt_mono (Nat.le_trans fc.1 ft.1) haf) (listFreshAt_mono ft.1 fc.2.2))
                (holdsAll_agrees hag1 hrf hroot)
                (holdsAll_append (holdsAll_agrees hag1 hpf hpcs) (fun f hf => by simp at hf; subst hf; exact hnott))
                (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) he vce
              rcases ihe with ⟨μ2, hag2, hna2, heve, hvte⟩
              have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono (Nat.le_trans fc.1 ft.1) hag2)
              have hvc' : evalSmtTerm μ2 oc.term = Val.bool false :=
                (evalSmtTerm_agrees (agreesUpTo_mono ft.1 hag2) oc.term fc.2.1).symm.trans hvc
              have hnott' : evalSmtTerm μ2 (.not oc.term) = Val.bool true := by simp [evalSmtTerm, hvc']
              refine ⟨μ2, hag12, holdsAll_append
                (holdsAll_append (holdsAll_agrees (agreesUpTo_mono ft.1 hag2) fc.2.2 hna1)
                  (holdsAll_guardTerms_when_false hvc'))
                (holdsAll_guardTerms_when_true hnott' hna2), ?_, ?_⟩
              · simp [evalExpr, symExecExpr, hevc, oc, ot, hvc, hvc', heve, evalSmtTerm]
              · simpa [symExecExpr, evalSmtTerm, oc, ot, hvc'] using hvte
  | @call callee sp args hsp hlen hargs =>
      have fa := symExecArgs_fresh specs σ c assums hσf args
      let oa := symExecArgs specs σ c assums args
      have hvcs_unfold : VCsValidUnder rootAssums pcs
          (oa.vcs ++ sp.requires.map fun req =>
            { goal := encodeSpecExpr (bindParamsSym sp.params oa.terms (fun _ => .intLit 0)) req,
              assumsBefore := assums ++ oa.newAssums, pathCondsBefore := [] }) := by
        simpa [symExecExpr, hsp] using hvcs
      have iha := symExecArgs_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
        hρΓ hσρ hσf hrf hpf haf hroot hpcs hass
        (tys := sp.params.map (·.ty)) (by simp [hlen])
        (fun i hi ht => by simpa using hargs i hi (by simpa using ht))
        (vcsValidUnder_append_left hvcs_unfold)
      rcases iha with ⟨μ1, hag1, hna1, heva, hvta⟩
      let argVals := oa.terms.map (evalSmtTerm μ1)
      have harg_len : argVals.length = sp.params.length := by
        simp [argVals, oa, symExecArgs_terms_length, hlen]
      have harg_tys : ∀ i (hi : i < argVals.length) (hp : i < sp.params.length),
          valHasType argVals[i] sp.params[i].ty := by
        intro i hi hp
        have hi' : i < oa.terms.length := by simpa [argVals] using hi
        have ht' : i < (sp.params.map (·.ty)).length := by simpa using hp
        simpa [argVals] using hvta i hi' ht'
      have hpre_hold : SpecPrecondsHold sp argVals := by
        intro req hreq
        have hvc_req := (vcsValidUnder_append_right hvcs_unfold)
          { goal := encodeSpecExpr (bindParamsSym sp.params oa.terms (fun _ => .intLit 0)) req,
            assumsBefore := assums ++ oa.newAssums, pathCondsBefore := [] }
          (List.mem_map.mpr ⟨req, hreq, rfl⟩)
          μ1
          (holdsAll_append (holdsAll_append (holdsAll_agrees hag1 hrf hroot) (holdsAll_agrees hag1 hpf hpcs))
            (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1))
        unfold holdsFormula at hvc_req
        rw [encodeSpecExpr_correct μ1 (bindParamsSym sp.params oa.terms (fun _ => .intLit 0))
              (bindParamsConc sp.params argVals defaultConcEnv)
              (bindParams_match μ1 sp.params oa.terms argVals (fun _ => .intLit 0) defaultConcEnv
                (fun _ => rfl) rfl)] at hvc_req
        exact hvc_req
      rcases hcs callee sp argVals hsp harg_len harg_tys hpre_hold with ⟨r, horacle, hrty, hpost⟩
      let μ2 := updateCallVal μ1 (oa.nextCounter + 1) r
      have hag_step : AgreesUpTo oa.nextCounter μ1 μ2 := updateCallVal_agrees_below μ1 oa.nextCounter r
      have hag12 : AgreesUpTo c μ μ2 := agreesUpTo_trans hag1 (agreesUpTo_mono fa.1 hag_step)
      have hfresh_val : evalSmtTerm μ2 (.ident (.call (oa.nextCounter + 1))) = r := by
        simp [evalSmtTerm, μ2, updateCallVal]
      have hterms_eq : oa.terms.map (evalSmtTerm μ2) = argVals := by
        simp only [argVals, List.map_inj_left]
        intro t ht
        exact (evalSmtTerm_agrees hag_step t (fa.2.1 t ht)).symm
      refine ⟨μ2, hag12, ?_, ?_, ?_⟩
      · simp only [symExecExpr, hsp]
        apply holdsAll_append
        · apply holdsAll_append
          · exact holdsAll_agrees hag_step fa.2.2 hna1
          · cases hrt : sp.retTy with
            | bool => intro f hf; cases hf
            | i64 =>
                intro f hf; simp at hf; subst hf
                rw [hrt] at hrty
                cases r with
                | bool _ => simp [valHasType] at hrty
                | int rv =>
                    have hv : μ2 (.call (oa.nextCounter + 1)) = Val.int rv := hfresh_val
                    simp only [holdsFormula, evalSmtTerm, oa, hv]
                    simpa [valHasType] using hrty
        · intro f hf
          simp at hf
          rcases hf with ⟨ens, hens, rfl⟩
          unfold holdsFormula
          rw [encodeSpecExpr_correct μ2
                (updateSymEnv (bindParamsSym sp.params oa.terms (fun _ => .intLit 0)) RESULT_SYM_ID
                  (.ident (.call (oa.nextCounter + 1))))
                (updateConcEnv (bindParamsConc sp.params argVals defaultConcEnv) RESULT_SYM_ID r)]
          · exact hpost ens hens
          · intro id
            simp only [updateSymEnv, updateConcEnv]
            split
            · exact hfresh_val
            · exact bindParams_match μ2 sp.params oa.terms argVals (fun _ => .intLit 0) defaultConcEnv
                (fun _ => rfl) hterms_eq id
      · simp [evalExpr, symExecExpr, hsp, oa, argVals, heva, horacle, hfresh_val]
      · simpa [symExecExpr, hsp, oa, hfresh_val] using hrty

theorem symExecArgs_sound
    (specs : FnName → Option VirSpec) (oracle : CallOracle)
    (hcs : ContractsSound specs oracle)
    (Γ : TyEnv) (ρ : ConcEnv) (σ : SymEnv) (c : CallId)
    (rootAssums pcs assums : List SmtTerm) (μ : SmtVal)
    (hρΓ : envMatchesTypes Γ ρ)
    (hσρ : ∀ id, evalSmtTerm μ (σ id) = ρ id)
    (hσf : ∀ id, TermFreshAt c (σ id))
    (hrf : ListFreshAt c rootAssums)
    (hpf : ListFreshAt c pcs)
    (haf : ListFreshAt c assums)
    (hroot : holdsAll μ rootAssums)
    (hpcs : holdsAll μ pcs)
    (hass : holdsAll μ assums) :
    ∀ {args : List VirExpr} {tys : List VirType},
      args.length = tys.length →
      (∀ i (hi : i < args.length) (ht : i < tys.length), ExprTyped specs Γ args[i] tys[i]) →
      VCsValidUnder rootAssums pcs (symExecArgs specs σ c assums args).vcs →
      let o := symExecArgs specs σ c assums args
      ∃ μ' : SmtVal,
        AgreesUpTo c μ μ' ∧
        holdsAll μ' o.newAssums ∧
        evalExprList oracle ρ args = some (o.terms.map (evalSmtTerm μ')) ∧
        (∀ i (hi : i < o.terms.length) (ht : i < tys.length),
          valHasType (evalSmtTerm μ' o.terms[i]) tys[i]) := by
  intro args tys hlen hargs hvcs
  cases args with
  | nil =>
      cases tys with
      | nil =>
          refine ⟨μ, agreesUpTo_refl c μ, (fun _ h => by cases h), rfl, (fun i hi _ => by cases hi)⟩
      | cons _ _ => simp at hlen
  | cons a rest =>
      cases tys with
      | nil => simp at hlen
      | cons ty restTys =>
          have fa := symExecExpr_fresh specs σ c assums hσf a
          let oa := symExecExpr specs σ c assums a
          have iha := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
            hρΓ hσρ hσf hrf hpf haf hroot hpcs hass
            (hargs 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
            (vcsValidUnder_append_left hvcs)
          rcases iha with ⟨μ1, hag1, hna1, heva, hvta⟩
          simp only [List.getElem_cons_zero] at heva hvta
          have ihr := symExecArgs_sound specs oracle hcs Γ ρ σ oa.nextCounter rootAssums pcs
            (assums ++ oa.newAssums) μ1 hρΓ
            (fun id => (evalSmtTerm_agrees hag1 (σ id) (hσf id)).symm.trans (hσρ id))
            (fun id => termFreshAt_mono fa.1 _ (hσf id))
            (listFreshAt_mono fa.1 hrf) (listFreshAt_mono fa.1 hpf)
            (listFreshAt_append (listFreshAt_mono fa.1 haf) fa.2.2)
            (holdsAll_agrees hag1 hrf hroot) (holdsAll_agrees hag1 hpf hpcs)
            (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1)
            (args := rest) (tys := restTys)
            (by simpa using hlen)
            (fun i hi ht => hargs (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ ht))
            (vcsValidUnder_append_right hvcs)
          rcases ihr with ⟨μ2, hag2, hna2, hevr, hvtr⟩
          have hag12 := agreesUpTo_trans hag1 (agreesUpTo_mono fa.1 hag2)
          have hta_eq := evalSmtTerm_agrees hag2 oa.term fa.2.1
          refine ⟨μ2, hag12, holdsAll_append (holdsAll_agrees hag2 fa.2.2 hna1) hna2, ?_, ?_⟩
          · simp [evalExprList, symExecArgs, oa, heva, hevr, hta_eq]
          · intro i hi ht
            cases i with
            | zero => simpa [symExecArgs, oa, hta_eq] using hvta
            | succ k =>
                have hk1 : k < (symExecArgs specs σ oa.nextCounter (assums ++ oa.newAssums) rest).terms.length :=
                  Nat.lt_of_succ_lt_succ hi
                have hk2 : k < restTys.length := Nat.lt_of_succ_lt_succ ht
                simpa [symExecArgs] using hvtr k hk1 hk2
end

-- ============================================================================
-- 8. Statement & Whole-Function Soundness (`symExecStmts_sound`, `function_vc_soundness`)
-- ============================================================================

def PathSafetyValid (rootAssums : List SmtTerm) (p : ExecPath) : Prop :=
  ∀ sv, sv ∈ p.safetyVCs →
    ObligationValid { premises := rootAssums ++ sv.pathCondsBefore ++ sv.assumsBefore, goal := sv.goal }

theorem symExecStmts_fresh (specs : FnName → Option VirSpec) (σ : SymEnv) (c : CallId)
    (pcs assums : List SmtTerm) (vcs : List SafetyVC)
    (hσ : ∀ id, TermFreshAt c (σ id)) (hpcs : ListFreshAt c pcs) (hass : ListFreshAt c assums)
    (stmts : List VirStmt) :
    ∀ p, p ∈ symExecStmts specs σ c pcs assums vcs stmts →
      c ≤ p.nextCounter ∧
      (∀ id, TermFreshAt p.nextCounter (p.outEnv id)) ∧
      ListFreshAt p.nextCounter p.pathConds ∧
      ListFreshAt p.nextCounter p.assums ∧
      (∀ rt, p.retTerm = some rt → TermFreshAt p.nextCounter rt) := by
  cases stmts with
  | nil =>
      intro p hp
      simp [symExecStmts] at hp
      subst hp
      exact ⟨Nat.le_refl _, hσ, hpcs, hass, (fun _ h => by cases h)⟩
  | cons s rest =>
      cases s with
      | bind id ty val =>
          intro p hp
          simp only [symExecStmts] at hp
          have fv := symExecExpr_fresh specs σ c assums hσ val
          let o := symExecExpr specs σ c assums val
          have hσ' : ∀ x, TermFreshAt o.nextCounter (updateSymEnv σ id o.term x) := by
            intro x; simp only [updateSymEnv]; split
            · exact fv.2.1
            · exact termFreshAt_mono fv.1 _ (hσ x)
          have hr := symExecStmts_fresh specs (updateSymEnv σ id o.term) o.nextCounter pcs (assums ++ o.newAssums)
            (vcs ++ stampPathConds pcs o.vcs) hσ' (listFreshAt_mono fv.1 hpcs)
            (listFreshAt_append (listFreshAt_mono fv.1 hass) fv.2.2) rest p hp
          exact ⟨Nat.le_trans fv.1 hr.1, hr.2⟩
      | discard val =>
          intro p hp
          simp only [symExecStmts] at hp
          have fv := symExecExpr_fresh specs σ c assums hσ val
          let o := symExecExpr specs σ c assums val
          have hr := symExecStmts_fresh specs σ o.nextCounter pcs (assums ++ o.newAssums)
            (vcs ++ stampPathConds pcs o.vcs) (fun x => termFreshAt_mono fv.1 _ (hσ x))
            (listFreshAt_mono fv.1 hpcs)
            (listFreshAt_append (listFreshAt_mono fv.1 hass) fv.2.2) rest p hp
          exact ⟨Nat.le_trans fv.1 hr.1, hr.2⟩
      | ret val =>
          intro p hp
          simp only [symExecStmts, List.mem_singleton] at hp
          subst hp
          have fv := symExecExpr_fresh specs σ c assums hσ val
          refine ⟨fv.1, fun x => termFreshAt_mono fv.1 _ (hσ x),
                  listFreshAt_mono fv.1 hpcs,
                  listFreshAt_append (listFreshAt_mono fv.1 hass) fv.2.2,
                  (fun rt hrt => by injection hrt with h; subst h; exact fv.2.1)⟩
      | branch cond tb eb =>
          intro p hp
          simp only [symExecStmts, List.mem_append, List.mem_flatMap] at hp
          have fc := symExecExpr_fresh specs σ c assums hσ cond
          let oc := symExecExpr specs σ c assums cond
          have hσc : ∀ x, TermFreshAt oc.nextCounter (σ x) := fun x => termFreshAt_mono fc.1 _ (hσ x)
          have hbaseA : ListFreshAt oc.nextCounter (assums ++ oc.newAssums) :=
            listFreshAt_append (listFreshAt_mono fc.1 hass) fc.2.2
          rcases hp with ⟨pt, hpt, hfin⟩ | ⟨pe, hpe, hfin⟩
          · have hptf := symExecStmts_fresh specs σ oc.nextCounter (pcs ++ [oc.term])
              (assums ++ oc.newAssums) (vcs ++ stampPathConds pcs oc.vcs)
              hσc (listFreshAt_append (listFreshAt_mono fc.1 hpcs) (fun t ht => by simp at ht; subst ht; exact fc.2.1))
              hbaseA tb pt hpt
            cases hrt : pt.retTerm with
            | some rt =>
                simp [hrt] at hfin; subst hfin
                exact ⟨Nat.le_trans fc.1 hptf.1, hptf.2⟩
            | none =>
                simp [hrt] at hfin
                have hrf := symExecStmts_fresh specs σ pt.nextCounter pt.pathConds pt.assums pt.safetyVCs
                  (fun x => termFreshAt_mono (Nat.le_trans fc.1 hptf.1) _ (hσ x))
                  hptf.2.2.1 hptf.2.2.2.1 rest p hfin
                exact ⟨Nat.le_trans (Nat.le_trans fc.1 hptf.1) hrf.1, hrf.2⟩
          · have hpef := symExecStmts_fresh specs σ oc.nextCounter (pcs ++ [.not oc.term])
              (assums ++ oc.newAssums) (vcs ++ stampPathConds pcs oc.vcs)
              hσc (listFreshAt_append (listFreshAt_mono fc.1 hpcs) (fun t ht => by simp at ht; subst ht; exact fc.2.1))
              hbaseA eb pe hpe
            cases hrt : pe.retTerm with
            | some rt =>
                simp [hrt] at hfin; subst hfin
                exact ⟨Nat.le_trans fc.1 hpef.1, hpef.2⟩
            | none =>
                simp [hrt] at hfin
                have hrf := symExecStmts_fresh specs σ pe.nextCounter pe.pathConds pe.assums pe.safetyVCs
                  (fun x => termFreshAt_mono (Nat.le_trans fc.1 hpef.1) _ (hσ x))
                  hpef.2.2.1 hpef.2.2.2.1 rest p hfin
                exact ⟨Nat.le_trans (Nat.le_trans fc.1 hpef.1) hrf.1, hrf.2⟩
termination_by stmts

theorem symExecStmts_nonempty (specs : FnName → Option VirSpec) (σ : SymEnv) (c : CallId)
    (pcs assums : List SmtTerm) (vcs : List SafetyVC) (stmts : List VirStmt) :
    (symExecStmts specs σ c pcs assums vcs stmts) ≠ [] := by
  cases stmts with
  | nil => simp [symExecStmts]
  | cons s rest =>
      cases s with
      | bind _ _ _ =>
          simp only [symExecStmts]
          exact symExecStmts_nonempty specs _ _ _ _ _ rest
      | discard _ =>
          simp only [symExecStmts]
          exact symExecStmts_nonempty specs _ _ _ _ _ rest
      | ret _ => simp [symExecStmts]
      | branch cond tb eb =>
          simp only [symExecStmts]
          intro h
          have h1 : (List.flatMap _ (symExecStmts specs σ _ _ _ _ tb)) = [] := (List.append_eq_nil_iff.mp h).1
          have htb := symExecStmts_nonempty specs σ (symExecExpr specs σ c assums cond).nextCounter
            (pcs ++ [(symExecExpr specs σ c assums cond).term])
            (assums ++ (symExecExpr specs σ c assums cond).newAssums)
            (vcs ++ stampPathConds pcs (symExecExpr specs σ c assums cond).vcs) tb
          cases htb_eq : symExecStmts specs σ (symExecExpr specs σ c assums cond).nextCounter
              (pcs ++ [(symExecExpr specs σ c assums cond).term])
              (assums ++ (symExecExpr specs σ c assums cond).newAssums)
              (vcs ++ stampPathConds pcs (symExecExpr specs σ c assums cond).vcs) tb with
          | nil => exact htb htb_eq
          | cons p0 _ =>
              rw [htb_eq] at h1
              simp only [List.flatMap_cons, List.append_eq_nil_iff] at h1
              cases hrt : p0.retTerm with
              | some _ => simp [hrt] at h1
              | none =>
                  simp [hrt] at h1
                  exact symExecStmts_nonempty specs _ _ _ _ _ rest h1.1
termination_by stmts

theorem symExecStmts_preserves_vcs (specs : FnName → Option VirSpec) (σ : SymEnv) (c : CallId)
    (pcs assums : List SmtTerm) (vcs : List SafetyVC) (stmts : List VirStmt) :
    ∀ p, p ∈ symExecStmts specs σ c pcs assums vcs stmts →
      ∀ sv, sv ∈ vcs → sv ∈ p.safetyVCs := by
  cases stmts with
  | nil =>
      intro p hp sv hsv; simp [symExecStmts] at hp; subst hp; exact hsv
  | cons s rest =>
      cases s with
      | bind _ _ _ =>
          intro p hp sv hsv
          simp only [symExecStmts] at hp
          exact symExecStmts_preserves_vcs specs _ _ _ _ _ rest p hp sv (List.mem_append_left _ hsv)
      | discard _ =>
          intro p hp sv hsv
          simp only [symExecStmts] at hp
          exact symExecStmts_preserves_vcs specs _ _ _ _ _ rest p hp sv (List.mem_append_left _ hsv)
      | ret _ =>
          intro p hp sv hsv
          simp [symExecStmts] at hp; subst hp
          exact List.mem_append_left _ hsv
      | branch cond tb eb =>
          intro p hp sv hsv
          simp only [symExecStmts, List.mem_append, List.mem_flatMap] at hp
          rcases hp with ⟨pt, hpt, hfin⟩ | ⟨pe, hpe, hfin⟩
          · have h1 := symExecStmts_preserves_vcs specs σ _ _ _ _ tb pt hpt sv (List.mem_append_left _ hsv)
            cases hrt : pt.retTerm with
            | some _ => simp [hrt] at hfin; subst hfin; exact h1
            | none => simp [hrt] at hfin; exact symExecStmts_preserves_vcs specs _ _ _ _ _ rest p hfin sv h1
          · have h1 := symExecStmts_preserves_vcs specs σ _ _ _ _ eb pe hpe sv (List.mem_append_left _ hsv)
            cases hrt : pe.retTerm with
            | some _ => simp [hrt] at hfin; subst hfin; exact h1
            | none => simp [hrt] at hfin; exact symExecStmts_preserves_vcs specs _ _ _ _ _ rest p hfin sv h1
termination_by stmts

theorem extract_vcs_from_paths {rootAssums pcs : List SmtTerm} {vcs : List SafetyVC}
    {paths : List ExecPath}
    (hne : paths ≠ [])
    (hall : ∀ p, p ∈ paths → PathSafetyValid rootAssums p)
    (hpres : ∀ p, p ∈ paths → ∀ sv, sv ∈ stampPathConds pcs vcs → sv ∈ p.safetyVCs) :
    VCsValidUnder rootAssums pcs vcs := by
  cases paths with
  | nil => exact absurd rfl hne
  | cons p0 _ =>
      intro vc hvc
      have hmem : { vc with pathCondsBefore := pcs } ∈ stampPathConds pcs vcs :=
        List.mem_map.mpr ⟨vc, hvc, rfl⟩
      exact hall p0 (List.mem_cons_self ..) { vc with pathCondsBefore := pcs }
        (hpres p0 (List.mem_cons_self ..) _ hmem)

/--
  Branch-Sensitive Statement Symbolic Execution Soundness Theorem:
  Covers `bind` (with lexical shadowing), `discard`, `branch` (both early-return and
  fallthrough), and `ret`. Whenever every path's safety VCs are valid, concrete evaluation
  never traps and matches an actual symbolic execution path `p ∈ symExecStmts ...`.
-/
theorem symExecStmts_sound
    (specs : FnName → Option VirSpec) (oracle : CallOracle)
    (hcs : ContractsSound specs oracle)
    (retTy : VirType) (rootAssums : List SmtTerm)
    (stmts : List VirStmt) (Γ : TyEnv) (ρ : ConcEnv) (σ : SymEnv) (c : CallId)
    (pcs assums : List SmtTerm) (vcs : List SafetyVC) (μ : SmtVal)
    (hty : StmtsTyped specs retTy Γ stmts)
    (hρΓ : envMatchesTypes Γ ρ)
    (hσρ : ∀ id, evalSmtTerm μ (σ id) = ρ id)
    (hσf : ∀ id, TermFreshAt c (σ id))
    (hrf : ListFreshAt c rootAssums)
    (hpf : ListFreshAt c pcs)
    (haf : ListFreshAt c assums)
    (hroot : holdsAll μ rootAssums)
    (hpcs : holdsAll μ pcs)
    (hass : holdsAll μ assums)
    (hvall : ∀ p, p ∈ symExecStmts specs σ c pcs assums vcs stmts → PathSafetyValid rootAssums p) :
    ∃ p ∈ symExecStmts specs σ c pcs assums vcs stmts,
      ∃ μ' : SmtVal,
        AgreesUpTo c μ μ' ∧
        holdsAll μ' p.pathConds ∧
        holdsAll μ' p.assums ∧
        match evalStmts oracle ρ stmts with
        | .trap => False
        | .returned v => ∃ rt, p.retTerm = some rt ∧ v = evalSmtTerm μ' rt ∧ valHasType v retTy
        | .fallthrough ρ' => p.retTerm = none ∧ (∀ id, evalSmtTerm μ' (p.outEnv id) = ρ' id) := by
  cases stmts with
  | nil =>
      simp only [symExecStmts]
      refine ⟨_, List.mem_cons_self .., μ, agreesUpTo_refl c μ, hpcs, hass, ?_⟩
      simp [evalStmts, hσρ]
  | cons s rest =>
      cases hty with
      | bind hval hrest =>
          rename_i id ty val
          simp only [symExecStmts] at hvall ⊢
          have fv := symExecExpr_fresh specs σ c assums hσf val
          let o := symExecExpr specs σ c assums val
          let σ' := updateSymEnv σ id o.term
          let vcs' := vcs ++ stampPathConds pcs o.vcs
          have hve : VCsValidUnder rootAssums pcs o.vcs :=
            extract_vcs_from_paths
              (symExecStmts_nonempty specs σ' o.nextCounter pcs (assums ++ o.newAssums) vcs' rest)
              hvall
              (fun p hp sv hsv => symExecStmts_preserves_vcs specs σ' o.nextCounter pcs (assums ++ o.newAssums) vcs' rest p hp sv (List.mem_append_right _ hsv))
          have ihe := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
            hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hval hve
          rcases ihe with ⟨μ1, hag1, hna1, hevv, hvtv⟩
          have hρΓ' : envMatchesTypes (updateTyEnv Γ id ty) (updateConcEnv ρ id (evalSmtTerm μ1 o.term)) := by
            intro x; simp only [updateTyEnv, updateConcEnv]; split
            · exact hvtv
            · exact hρΓ x
          have hσρ' : ∀ x, evalSmtTerm μ1 (σ' x) = updateConcEnv ρ id (evalSmtTerm μ1 o.term) x := by
            intro x; simp only [σ', updateSymEnv, updateConcEnv]; split
            · rfl
            · exact (evalSmtTerm_agrees hag1 (σ x) (hσf x)).symm.trans (hσρ x)
          have hσf' : ∀ x, TermFreshAt o.nextCounter (σ' x) := by
            intro x; simp only [σ', updateSymEnv]; split
            · exact fv.2.1
            · exact termFreshAt_mono fv.1 _ (hσf x)
          have ihr := symExecStmts_sound specs oracle hcs retTy rootAssums rest
            (updateTyEnv Γ id ty) (updateConcEnv ρ id (evalSmtTerm μ1 o.term)) σ'
            o.nextCounter pcs (assums ++ o.newAssums) vcs' μ1 hrest hρΓ' hσρ' hσf'
            (listFreshAt_mono fv.1 hrf) (listFreshAt_mono fv.1 hpf)
            (listFreshAt_append (listFreshAt_mono fv.1 haf) fv.2.2)
            (holdsAll_agrees hag1 hrf hroot) (holdsAll_agrees hag1 hpf hpcs)
            (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) hvall
          rcases ihr with ⟨p, hp, μ2, hag2, hp2, ha2, hmatch⟩
          refine ⟨p, hp, μ2, agreesUpTo_trans hag1 (agreesUpTo_mono fv.1 hag2), hp2, ha2, ?_⟩
          simpa [evalStmts, evalStmt, hevv] using hmatch
      | discard hval hrest =>
          rename_i val ty
          simp only [symExecStmts] at hvall ⊢
          have fv := symExecExpr_fresh specs σ c assums hσf val
          let o := symExecExpr specs σ c assums val
          let vcs' := vcs ++ stampPathConds pcs o.vcs
          have hve : VCsValidUnder rootAssums pcs o.vcs :=
            extract_vcs_from_paths
              (symExecStmts_nonempty specs σ o.nextCounter pcs (assums ++ o.newAssums) vcs' rest)
              hvall
              (fun p hp sv hsv => symExecStmts_preserves_vcs specs σ o.nextCounter pcs (assums ++ o.newAssums) vcs' rest p hp sv (List.mem_append_right _ hsv))
          have ihe := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
            hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hval hve
          rcases ihe with ⟨μ1, hag1, hna1, hevv, _⟩
          have ihr := symExecStmts_sound specs oracle hcs retTy rootAssums rest
            Γ ρ σ o.nextCounter pcs (assums ++ o.newAssums) vcs' μ1 hrest hρΓ
            (fun x => (evalSmtTerm_agrees hag1 (σ x) (hσf x)).symm.trans (hσρ x))
            (fun x => termFreshAt_mono fv.1 _ (hσf x))
            (listFreshAt_mono fv.1 hrf) (listFreshAt_mono fv.1 hpf)
            (listFreshAt_append (listFreshAt_mono fv.1 haf) fv.2.2)
            (holdsAll_agrees hag1 hrf hroot) (holdsAll_agrees hag1 hpf hpcs)
            (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1) hvall
          rcases ihr with ⟨p, hp, μ2, hag2, hp2, ha2, hmatch⟩
          refine ⟨p, hp, μ2, agreesUpTo_trans hag1 (agreesUpTo_mono fv.1 hag2), hp2, ha2, ?_⟩
          simpa [evalStmts, evalStmt, hevv] using hmatch
      | ret hval =>
          rename_i val
          let o := symExecExpr specs σ c assums val
          have hve : VCsValidUnder rootAssums pcs o.vcs :=
            extract_vcs_from_paths (by simp [symExecStmts]) hvall
              (fun p hp sv hsv => by
                simp [symExecStmts] at hp; subst hp
                exact List.mem_append_right _ hsv)
          have ihe := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
            hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hval hve
          rcases ihe with ⟨μ1, hag1, hna1, hevv, hvtv⟩
          simp only [symExecStmts]
          refine ⟨_, List.mem_cons_self .., μ1, hag1,
                  holdsAll_agrees hag1 hpf hpcs,
                  holdsAll_append (holdsAll_agrees hag1 haf hass) hna1, ?_⟩
          simp [evalStmts, evalStmt, hevv, hvtv]
      | branch hcond htb heb hrest =>
          rename_i cond tb eb
          have fc := symExecExpr_fresh specs σ c assums hσf cond
          let oc := symExecExpr specs σ c assums cond
          let baseVCs := vcs ++ stampPathConds pcs oc.vcs
          let baseAssums := assums ++ oc.newAssums
          let thenPaths := symExecStmts specs σ oc.nextCounter (pcs ++ [oc.term]) baseAssums baseVCs tb
          let elsePaths := symExecStmts specs σ oc.nextCounter (pcs ++ [.not oc.term]) baseAssums baseVCs eb
          have hvall_then : ∀ pt, pt ∈ thenPaths → PathSafetyValid rootAssums pt := by
            intro pt hpt sv hsv
            cases hrt : pt.retTerm with
            | some _ =>
                have hmem : pt ∈ symExecStmts specs σ c pcs assums vcs (.branch cond tb eb :: rest) := by
                  simp only [symExecStmts, List.mem_append, List.mem_flatMap]
                  exact Or.inl ⟨pt, hpt, by simp [hrt]⟩
                exact hvall pt hmem sv hsv
            | none =>
                have hne := symExecStmts_nonempty specs σ pt.nextCounter pt.pathConds pt.assums pt.safetyVCs rest
                cases hfp : symExecStmts specs σ pt.nextCounter pt.pathConds pt.assums pt.safetyVCs rest with
                | nil => exact absurd hfp hne
                | cons p0 _ =>
                    have hmem : p0 ∈ symExecStmts specs σ c pcs assums vcs (.branch cond tb eb :: rest) := by
                      simp only [symExecStmts, List.mem_append, List.mem_flatMap]
                      exact Or.inl ⟨pt, hpt, by simp [hrt, hfp]⟩
                    have hpres := symExecStmts_preserves_vcs specs σ pt.nextCounter pt.pathConds pt.assums pt.safetyVCs rest
                      p0 (by rw [hfp]; exact List.mem_cons_self ..) sv hsv
                    exact hvall p0 hmem sv hpres
          have hvall_else : ∀ pe, pe ∈ elsePaths → PathSafetyValid rootAssums pe := by
            intro pe hpe sv hsv
            cases hrt : pe.retTerm with
            | some _ =>
                have hmem : pe ∈ symExecStmts specs σ c pcs assums vcs (.branch cond tb eb :: rest) := by
                  simp only [symExecStmts, List.mem_append, List.mem_flatMap]
                  exact Or.inr ⟨pe, hpe, by simp [hrt]⟩
                exact hvall pe hmem sv hsv
            | none =>
                have hne := symExecStmts_nonempty specs σ pe.nextCounter pe.pathConds pe.assums pe.safetyVCs rest
                cases hfp : symExecStmts specs σ pe.nextCounter pe.pathConds pe.assums pe.safetyVCs rest with
                | nil => exact absurd hfp hne
                | cons p0 _ =>
                    have hmem : p0 ∈ symExecStmts specs σ c pcs assums vcs (.branch cond tb eb :: rest) := by
                      simp only [symExecStmts, List.mem_append, List.mem_flatMap]
                      exact Or.inr ⟨pe, hpe, by simp [hrt, hfp]⟩
                    have hpres := symExecStmts_preserves_vcs specs σ pe.nextCounter pe.pathConds pe.assums pe.safetyVCs rest
                      p0 (by rw [hfp]; exact List.mem_cons_self ..) sv hsv
                    exact hvall p0 hmem sv hpres
          have hvc_cond : VCsValidUnder rootAssums pcs oc.vcs :=
            extract_vcs_from_paths
              (symExecStmts_nonempty specs σ oc.nextCounter (pcs ++ [oc.term]) baseAssums baseVCs tb)
              hvall_then
              (fun pt hpt sv hsv => symExecStmts_preserves_vcs specs σ oc.nextCounter (pcs ++ [oc.term]) baseAssums baseVCs tb
                pt hpt sv (List.mem_append_right _ hsv))
          have ihc := symExecExpr_sound specs oracle hcs Γ ρ σ c rootAssums pcs assums μ
            hρΓ hσρ hσf hrf hpf haf hroot hpcs hass hcond hvc_cond
          rcases ihc with ⟨μ1, hag1, hna1, hevc, hvtc⟩
          cases hcv : evalSmtTerm μ1 oc.term with
          | int _ =>
              rw [hcv] at hvtc
              simp [valHasType] at hvtc
          | bool bc =>
              cases bc with
              | true =>
                  have hevc_true : evalExpr oracle ρ cond = some (Val.bool true) := by
                    simpa [oc, hcv] using hevc
                  have iht := symExecStmts_sound specs oracle hcs retTy rootAssums tb Γ ρ σ oc.nextCounter
                    (pcs ++ [oc.term]) baseAssums baseVCs μ1 htb hρΓ
                    (fun x => (evalSmtTerm_agrees hag1 (σ x) (hσf x)).symm.trans (hσρ x))
                    (fun x => termFreshAt_mono fc.1 _ (hσf x))
                    (listFreshAt_mono fc.1 hrf)
                    (listFreshAt_append (listFreshAt_mono fc.1 hpf) (fun t ht => by simp at ht; subst ht; exact fc.2.1))
                    (listFreshAt_append (listFreshAt_mono fc.1 haf) fc.2.2)
                    (holdsAll_agrees hag1 hrf hroot)
                    (holdsAll_append (holdsAll_agrees hag1 hpf hpcs) (fun f hf => by simp at hf; subst hf; exact hcv))
                    (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1)
                    hvall_then
                  rcases iht with ⟨pt, hpt, μ2, hag2, hp2, ha2, hmt⟩
                  have hptf := symExecStmts_fresh specs σ oc.nextCounter (pcs ++ [oc.term]) baseAssums baseVCs
                    (fun x => termFreshAt_mono fc.1 _ (hσf x))
                    (listFreshAt_append (listFreshAt_mono fc.1 hpf) (fun t ht => by simp at ht; subst ht; exact fc.2.1))
                    (listFreshAt_append (listFreshAt_mono fc.1 haf) fc.2.2) tb pt hpt
                  cases htb_eval : evalStmts oracle ρ tb with
                  | trap => simp [htb_eval] at hmt
                  | returned v =>
                      simp [htb_eval] at hmt
                      rcases hmt with ⟨rt, hrt, hv, hvty⟩
                      have hmem : pt ∈ symExecStmts specs σ c pcs assums vcs (.branch cond tb eb :: rest) := by
                        simp only [symExecStmts, List.mem_append, List.mem_flatMap]
                        exact Or.inl ⟨pt, hpt, by simp [hrt]⟩
                      refine ⟨pt, hmem, μ2, agreesUpTo_trans hag1 (agreesUpTo_mono fc.1 hag2), hp2, ha2, ?_⟩
                      simp only [evalStmts, evalStmt, hevc_true, htb_eval]
                      exact ⟨rt, hrt, hv, hvty⟩
                  | fallthrough ρt =>
                      simp [htb_eval] at hmt
                      rcases hmt with ⟨hrt_none, _⟩
                      have hvall_cont : ∀ p, p ∈ symExecStmts specs σ pt.nextCounter pt.pathConds pt.assums pt.safetyVCs rest →
                          PathSafetyValid rootAssums p := by
                        intro p hp
                        apply hvall p
                        simp only [symExecStmts, List.mem_append, List.mem_flatMap]
                        exact Or.inl ⟨pt, hpt, by simp [hrt_none, hp]⟩
                      have hσ_pt : ∀ x, evalSmtTerm μ2 (σ x) = ρ x := by
                        intro x
                        exact (evalSmtTerm_agrees (agreesUpTo_trans hag1 (agreesUpTo_mono fc.1 hag2)) (σ x) (hσf x)).symm.trans (hσρ x)
                      have ihcont := symExecStmts_sound specs oracle hcs retTy rootAssums rest
                        Γ ρ σ pt.nextCounter pt.pathConds pt.assums pt.safetyVCs μ2
                        hrest hρΓ hσ_pt
                        (fun x => termFreshAt_mono (Nat.le_trans fc.1 hptf.1) _ (hσf x))
                        (listFreshAt_mono (Nat.le_trans fc.1 hptf.1) hrf)
                        hptf.2.2.1 hptf.2.2.2.1
                        (holdsAll_agrees (agreesUpTo_trans hag1 (agreesUpTo_mono fc.1 hag2)) hrf hroot)
                        hp2 ha2 hvall_cont
                      rcases ihcont with ⟨pf, hpf_mem, μ3, hag3, hpf3, haf3, hm3⟩
                      have hmem : pf ∈ symExecStmts specs σ c pcs assums vcs (.branch cond tb eb :: rest) := by
                        simp only [symExecStmts, List.mem_append, List.mem_flatMap]
                        exact Or.inl ⟨pt, hpt, by simp [hrt_none, hpf_mem]⟩
                      have hag123 := agreesUpTo_trans (agreesUpTo_trans hag1 (agreesUpTo_mono fc.1 hag2))
                        (agreesUpTo_mono (Nat.le_trans fc.1 hptf.1) hag3)
                      refine ⟨pf, hmem, μ3, hag123, hpf3, haf3, ?_⟩
                      simpa [evalStmts, evalStmt, hevc_true, htb_eval] using hm3
              | false =>
                  have hevc_false : evalExpr oracle ρ cond = some (Val.bool false) := by
                    simpa [oc, hcv] using hevc
                  have hnott : evalSmtTerm μ1 (.not oc.term) = Val.bool true := by simp [evalSmtTerm, hcv]
                  have ihe := symExecStmts_sound specs oracle hcs retTy rootAssums eb Γ ρ σ oc.nextCounter
                    (pcs ++ [.not oc.term]) baseAssums baseVCs μ1 heb hρΓ
                    (fun x => (evalSmtTerm_agrees hag1 (σ x) (hσf x)).symm.trans (hσρ x))
                    (fun x => termFreshAt_mono fc.1 _ (hσf x))
                    (listFreshAt_mono fc.1 hrf)
                    (listFreshAt_append (listFreshAt_mono fc.1 hpf) (fun t ht => by simp at ht; subst ht; exact fc.2.1))
                    (listFreshAt_append (listFreshAt_mono fc.1 haf) fc.2.2)
                    (holdsAll_agrees hag1 hrf hroot)
                    (holdsAll_append (holdsAll_agrees hag1 hpf hpcs) (fun f hf => by simp at hf; subst hf; exact hnott))
                    (holdsAll_append (holdsAll_agrees hag1 haf hass) hna1)
                    hvall_else
                  rcases ihe with ⟨pe, hpe, μ2, hag2, hp2, ha2, hme⟩
                  have hpef := symExecStmts_fresh specs σ oc.nextCounter (pcs ++ [.not oc.term]) baseAssums baseVCs
                    (fun x => termFreshAt_mono fc.1 _ (hσf x))
                    (listFreshAt_append (listFreshAt_mono fc.1 hpf) (fun t ht => by simp at ht; subst ht; exact fc.2.1))
                    (listFreshAt_append (listFreshAt_mono fc.1 haf) fc.2.2) eb pe hpe
                  cases heb_eval : evalStmts oracle ρ eb with
                  | trap => simp [heb_eval] at hme
                  | returned v =>
                      simp [heb_eval] at hme
                      rcases hme with ⟨rt, hrt, hv, hvty⟩
                      have hmem : pe ∈ symExecStmts specs σ c pcs assums vcs (.branch cond tb eb :: rest) := by
                        simp only [symExecStmts, List.mem_append, List.mem_flatMap]
                        exact Or.inr ⟨pe, hpe, by simp [hrt]⟩
                      refine ⟨pe, hmem, μ2, agreesUpTo_trans hag1 (agreesUpTo_mono fc.1 hag2), hp2, ha2, ?_⟩
                      simp only [evalStmts, evalStmt, hevc_false, heb_eval]
                      exact ⟨rt, hrt, hv, hvty⟩
                  | fallthrough ρe =>
                      simp [heb_eval] at hme
                      rcases hme with ⟨hrt_none, _⟩
                      have hvall_cont : ∀ p, p ∈ symExecStmts specs σ pe.nextCounter pe.pathConds pe.assums pe.safetyVCs rest →
                          PathSafetyValid rootAssums p := by
                        intro p hp
                        apply hvall p
                        simp only [symExecStmts, List.mem_append, List.mem_flatMap]
                        exact Or.inr ⟨pe, hpe, by simp [hrt_none, hp]⟩
                      have hσ_pe : ∀ x, evalSmtTerm μ2 (σ x) = ρ x := by
                        intro x
                        exact (evalSmtTerm_agrees (agreesUpTo_trans hag1 (agreesUpTo_mono fc.1 hag2)) (σ x) (hσf x)).symm.trans (hσρ x)
                      have ihcont := symExecStmts_sound specs oracle hcs retTy rootAssums rest
                        Γ ρ σ pe.nextCounter pe.pathConds pe.assums pe.safetyVCs μ2
                        hrest hρΓ hσ_pe
                        (fun x => termFreshAt_mono (Nat.le_trans fc.1 hpef.1) _ (hσf x))
                        (listFreshAt_mono (Nat.le_trans fc.1 hpef.1) hrf)
                        hpef.2.2.1 hpef.2.2.2.1
                        (holdsAll_agrees (agreesUpTo_trans hag1 (agreesUpTo_mono fc.1 hag2)) hrf hroot)
                        hp2 ha2 hvall_cont
                      rcases ihcont with ⟨pf, hpf_mem, μ3, hag3, hpf3, haf3, hm3⟩
                      have hmem : pf ∈ symExecStmts specs σ c pcs assums vcs (.branch cond tb eb :: rest) := by
                        simp only [symExecStmts, List.mem_append, List.mem_flatMap]
                        exact Or.inr ⟨pe, hpe, by simp [hrt_none, hpf_mem]⟩
                      have hag123 := agreesUpTo_trans (agreesUpTo_trans hag1 (agreesUpTo_mono fc.1 hag2))
                        (agreesUpTo_mono (Nat.le_trans fc.1 hpef.1) hag3)
                      refine ⟨pf, hmem, μ3, hag123, hpf3, haf3, ?_⟩
                      simpa [evalStmts, evalStmt, hevc_false, heb_eval] using hm3
termination_by stmts

def FnPrecondsHold (fn : VirFn) (args : List Val) : Prop :=
  let env := bindParamsConc fn.params args defaultConcEnv
  ∀ req, req ∈ fn.requires → evalSpecExpr env req = Val.bool true

def FnPostcondsHold (fn : VirFn) (args : List Val) (ret : Val) : Prop :=
  let env := updateConcEnv (bindParamsConc fn.params args defaultConcEnv) RESULT_SYM_ID ret
  ∀ ens, ens ∈ fn.ensures → evalSpecExpr env ens = Val.bool true

theorem bindParams_matches_types (params : List VirParam) (args : List Val)
    (hdup : (params.map (·.id)).Nodup)
    (hlen : args.length = params.length)
    (htys : ∀ i (hi : i < args.length) (hp : i < params.length), valHasType args[i] params[i].ty) :
    envMatchesTypes (bindParamsTy params (fun _ => .i64)) (bindParamsConc params args defaultConcEnv) := by
  induction params generalizing args with
  | nil =>
      cases args with
      | nil => intro id; simp [bindParamsTy, bindParamsConc, defaultConcEnv, valHasType, inBounds, I64_MIN, I64_MAX]
      | cons _ _ => simp at hlen
  | cons p ps ih =>
      cases args with
      | nil => simp at hlen
      | cons a as =>
          simp only [List.map_cons, List.nodup_cons] at hdup
          intro id
          simp only [bindParamsTy, bindParamsConc, updateTyEnv, updateConcEnv]
          split
          · exact htys 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          · exact ih as hdup.2 (by simpa using hlen)
              (fun i hi hp => htys (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hp)) id

theorem paramBoundAssums_fresh (params : List VirParam) :
    ListFreshAt 0 (paramBoundAssums params) := by
  intro t ht
  simp [paramBoundAssums] at ht
  rcases ht with ⟨p, _, hp⟩
  cases hty : p.ty with
  | bool => simp [hty] at hp
  | i64 => simp [hty] at hp; subst hp; trivial

theorem paramBoundAssums_hold (params : List VirParam) (ρ : ConcEnv) (Γ : TyEnv)
    (hρΓ : envMatchesTypes Γ ρ)
    (hpΓ : ∀ p, p ∈ params → Γ p.id = p.ty)
    (μ : SmtVal) (hμ : ∀ id, μ (.sym id) = ρ id) :
    holdsAll μ (paramBoundAssums params) := by
  intro f hf
  simp [paramBoundAssums] at hf
  rcases hf with ⟨p, hpmem, hp⟩
  cases hty : p.ty with
  | bool => simp [hty] at hp
  | i64 =>
      simp [hty] at hp; subst hp
      have hvt := hρΓ p.id
      rw [hpΓ p hpmem, hty] at hvt
      cases hval : ρ p.id with
      | bool _ => simp [hval, valHasType] at hvt
      | int v =>
          simp [hval, valHasType] at hvt
          simp [holdsFormula, evalSmtTerm, hμ p.id, hval, hvt]

theorem bindParamsTy_lookup (params : List VirParam) (base : TyEnv)
    (hdup : (params.map (·.id)).Nodup) :
    ∀ p, p ∈ params → bindParamsTy params base p.id = p.ty := by
  induction params with
  | nil => intro p hp; cases hp
  | cons q qs ih =>
      simp only [List.map_cons, List.nodup_cons] at hdup
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · simp [bindParamsTy, updateTyEnv]
      · have hne : p.id ≠ q.id := by
          intro heq
          apply hdup.1
          rw [← heq]
          exact List.mem_map.mpr ⟨p, hmem, rfl⟩
        simp [bindParamsTy, updateTyEnv, hne, ih hdup.2 p hmem]

/--
  CROWN-JEWEL WHOLE-FUNCTION VC SOUNDNESS THEOREM (proof-complete):
  For any well-typed function `fn : VirFn` with unique parameter `SymbolId`s,
  if every Verification Obligation generated by `generateFunctionVCs specs fn` is SMT-valid
  (`AllFunctionVCsValid specs fn`), and all callees satisfy their contracts (`ContractsSound`),
  then for EVERY well-typed input vector `args` satisfying `fn.requires`:
    1. Concrete execution `evalFn oracle fn args` NEVER traps and terminates with `some r`,
    2. `r` is well-typed (`valHasType r fn.retTy`), and
    3. `r` satisfies every postcondition in `fn.ensures` (`FnPostcondsHold fn args r`).
-/
theorem function_vc_soundness
    (specs : FnName → Option VirSpec) (oracle : CallOracle) (fn : VirFn)
    (hcs : ContractsSound specs oracle)
    (hdup : (fn.params.map (·.id)).Nodup)
    (htyped : StmtsTyped specs fn.retTy (bindParamsTy fn.params (fun _ => .i64)) fn.body)
    (hallValid : AllFunctionVCsValid specs fn) :
    ∀ args : List Val,
      args.length = fn.params.length →
      (∀ i (hi : i < args.length) (hp : i < fn.params.length), valHasType args[i] fn.params[i].ty) →
      FnPrecondsHold fn args →
      ∃ r : Val,
        evalFn oracle fn args = some r ∧
        valHasType r fn.retTy ∧
        FnPostcondsHold fn args r := by
  intro args hlen htys hpre
  let Γ := bindParamsTy fn.params (fun _ => .i64)
  let ρ := bindParamsConc fn.params args defaultConcEnv
  let μ0 : SmtVal := fun x => match x with | .sym id => ρ id | _ => .int 0
  let rootAssums := paramBoundAssums fn.params ++ fn.requires.map (encodeSpecExpr paramSymEnv)
  have hρΓ : envMatchesTypes Γ ρ := bindParams_matches_types fn.params args hdup hlen htys
  have hσρ : ∀ id, evalSmtTerm μ0 (paramSymEnv id) = ρ id := fun _ => rfl
  have hσf : ∀ id, TermFreshAt 0 (paramSymEnv id) := fun _ => trivial
  have hrf : ListFreshAt 0 rootAssums :=
    listFreshAt_append (paramBoundAssums_fresh fn.params)
      (fun t ht => by
        simp at ht
        rcases ht with ⟨req, _, rfl⟩
        exact encodeSpecExpr_fresh 0 paramSymEnv hσf req)
  have hroot : holdsAll μ0 rootAssums := by
    apply holdsAll_append
    · exact paramBoundAssums_hold fn.params ρ Γ hρΓ (bindParamsTy_lookup fn.params _ hdup) μ0 (fun _ => rfl)
    · intro f hf
      simp at hf
      rcases hf with ⟨req, hreq, rfl⟩
      unfold holdsFormula
      rw [encodeSpecExpr_correct μ0 paramSymEnv ρ hσρ req]
      exact hpre req hreq
  have hvall_paths : ∀ p, p ∈ symExecStmts specs paramSymEnv 0 [] [] [] fn.body → PathSafetyValid rootAssums p := by
    intro p hp sv hsv
    apply hallValid
    simp only [generateFunctionVCs, List.mem_flatMap]
    refine ⟨p, hp, List.mem_append_left _ (List.mem_map.mpr ⟨sv, hsv, rfl⟩)⟩
  have hstmts := symExecStmts_sound specs oracle hcs fn.retTy rootAssums fn.body Γ ρ paramSymEnv 0 [] [] [] μ0
    htyped hρΓ hσρ hσf hrf (fun _ h => by cases h) (fun _ h => by cases h)
    hroot (fun _ h => by cases h) (fun _ h => by cases h) hvall_paths
  rcases hstmts with ⟨p, hp, μ', hag, hpcs', hass', hmatch⟩
  have hroot' : holdsAll μ' rootAssums := holdsAll_agrees hag hrf hroot
  cases hev : evalStmts oracle ρ fn.body with
  | trap => simp [hev] at hmatch
  | fallthrough ρ' =>
      simp [hev] at hmatch
      rcases hmatch with ⟨hnone, _⟩
      have hfalse_ob := hallValid
        { premises := rootAssums ++ p.pathConds ++ p.assums, goal := .boolLit false }
        (by
          simp only [generateFunctionVCs, List.mem_flatMap]
          refine ⟨p, hp, List.mem_append_right _ ?_⟩
          simp [hnone, rootAssums, List.append_assoc])
        μ' (holdsAll_append (holdsAll_append hroot' hpcs') hass')
      simp [holdsFormula, evalSmtTerm] at hfalse_ob
  | returned r =>
      simp [hev] at hmatch
      rcases hmatch with ⟨rt, hrt, hr_eq, hr_ty⟩
      refine ⟨r, ?_, hr_ty, ?_⟩
      · simp [evalFn, ρ, hev]
      · intro ens hens
        have hpost_ob := hallValid
          { premises := rootAssums ++ p.pathConds ++ p.assums,
            goal := encodeSpecExpr (updateSymEnv paramSymEnv RESULT_SYM_ID rt) ens }
          (by
            simp only [generateFunctionVCs, List.mem_flatMap]
            refine ⟨p, hp, List.mem_append_right _ ?_⟩
            simp only [hrt]
            exact List.mem_map.mpr ⟨ens, hens, rfl⟩)
          μ' (holdsAll_append (holdsAll_append hroot' hpcs') hass')
        unfold holdsFormula at hpost_ob
        rw [encodeSpecExpr_correct μ' (updateSymEnv paramSymEnv RESULT_SYM_ID rt)
              (updateConcEnv ρ RESULT_SYM_ID r)] at hpost_ob
        · exact hpost_ob
        · intro id
          simp only [updateSymEnv, updateConcEnv]
          split
          · exact hr_eq.symm
          · exact (hag.1 id).symm

end AxiomCore
