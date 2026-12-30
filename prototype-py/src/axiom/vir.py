"""Static type checking, effect checking, and Independent Typed Verification IR (VIR).

Typed VIR is completely independent of source AST nodes:
  - Every parameter and every `let` binding (including shadowed locals) is assigned
    a unique integer `SymbolId` (`sym_id >= 1`; `RESULT_SYM_ID = 0` is reserved for
    postcondition `result`).
  - Every operator is lowered to an explicit, typed semantic operation (`VirCheckedAdd`,
    `VirCheckedTruncDiv`, `VirShortAnd`, `VirSelect`, `VirCall`, etc.).
  - Downstream passes (VC generation, independent VIR interpreter, code generation)
    never depend on raw source identifier strings for variable identity.
"""

from __future__ import annotations

from dataclasses import dataclass

from .ast_nodes import (
    BinaryOp,
    BoolLit,
    CallExpr,
    Expr,
    FnSpec,
    IfExpr,
    IfStmt,
    ImplFile,
    IntLit,
    LetStmt,
    ReturnStmt,
    SpecFile,
    Stmt,
    UnaryOp,
    Var,
)

VALID_TYPES = {"i64", "bool"}
RESULT_SYM_ID = 0


class TypeCheckError(Exception):
    pass


# --- Independent Typed VIR Data Model ---


@dataclass(frozen=True)
class VirSymbol:
    """Unique compiler-allocated symbol identity (disjoint from raw source text)."""

    id: int
    source_name: str
    type_name: str
    mutable: bool = False


@dataclass(frozen=True)
class VirConstI64:
    value: int


@dataclass(frozen=True)
class VirConstBool:
    value: bool


@dataclass(frozen=True)
class VirVar:
    sym_id: int
    type_name: str


@dataclass(frozen=True)
class VirCheckedNeg:
    operand: VirExpr


@dataclass(frozen=True)
class VirBoolNot:
    operand: VirExpr


@dataclass(frozen=True)
class VirCheckedAdd:
    left: VirExpr
    right: VirExpr


@dataclass(frozen=True)
class VirCheckedSub:
    left: VirExpr
    right: VirExpr


@dataclass(frozen=True)
class VirCheckedMul:
    left: VirExpr
    right: VirExpr


@dataclass(frozen=True)
class VirCheckedTruncDiv:
    left: VirExpr
    right: VirExpr


@dataclass(frozen=True)
class VirCheckedTruncMod:
    left: VirExpr
    right: VirExpr


@dataclass(frozen=True)
class VirEq:
    left: VirExpr
    right: VirExpr


@dataclass(frozen=True)
class VirNe:
    left: VirExpr
    right: VirExpr


@dataclass(frozen=True)
class VirLt:
    left: VirExpr
    right: VirExpr


@dataclass(frozen=True)
class VirLe:
    left: VirExpr
    right: VirExpr


@dataclass(frozen=True)
class VirGt:
    left: VirExpr
    right: VirExpr


@dataclass(frozen=True)
class VirGe:
    left: VirExpr
    right: VirExpr


@dataclass(frozen=True)
class VirShortAnd:
    left: VirExpr
    right: VirExpr


@dataclass(frozen=True)
class VirShortOr:
    left: VirExpr
    right: VirExpr


@dataclass(frozen=True)
class VirImplies:
    left: VirExpr
    right: VirExpr


@dataclass(frozen=True)
class VirSelect:
    cond: VirExpr
    then_expr: VirExpr
    else_expr: VirExpr
    type_name: str


@dataclass(frozen=True)
class VirCall:
    callee: str
    args: tuple[VirExpr, ...]
    ret_type: str


VirExpr = (
    VirConstI64
    | VirConstBool
    | VirVar
    | VirCheckedNeg
    | VirBoolNot
    | VirCheckedAdd
    | VirCheckedSub
    | VirCheckedMul
    | VirCheckedTruncDiv
    | VirCheckedTruncMod
    | VirEq
    | VirNe
    | VirLt
    | VirLe
    | VirGt
    | VirGe
    | VirShortAnd
    | VirShortOr
    | VirImplies
    | VirSelect
    | VirCall
)


@dataclass(frozen=True)
class VirBind:
    sym_id: int
    type_name: str
    value: VirExpr


@dataclass(frozen=True)
class VirDiscard:
    value: VirExpr


@dataclass(frozen=True)
class VirBranch:
    cond: VirExpr
    then_body: tuple[VirStmt, ...]
    else_body: tuple[VirStmt, ...]


@dataclass(frozen=True)
class VirReturn:
    value: VirExpr


VirStmt = VirBind | VirDiscard | VirBranch | VirReturn


@dataclass(frozen=True)
class VirSpec:
    """Lowered function specification in Typed VIR (contracts use SymbolId, not names)."""

    name: str
    params: tuple[VirSymbol, ...]
    ret_type: str
    effects: tuple[str, ...]
    modifies: tuple[int, ...]
    requires: tuple[VirExpr, ...]
    ensures: tuple[VirExpr, ...]


@dataclass(frozen=True)
class VerifiedFnIR:
    """Independent Typed Verification IR for a function (contains zero AST nodes)."""

    name: str
    params: tuple[VirSymbol, ...]
    symbols: tuple[VirSymbol, ...]
    ret_type: str
    spec_effects: tuple[str, ...]
    impl_effects: tuple[str, ...]
    modifies: tuple[int, ...]
    requires: tuple[VirExpr, ...]
    ensures: tuple[VirExpr, ...]
    impl_requires: tuple[VirExpr, ...]
    body: tuple[VirStmt, ...]


def vir_expr_type(expr: VirExpr) -> str:
    """Returns the static type (`i64` or `bool`) of any Typed VIR expression."""
    if isinstance(
        expr,
        (
            VirConstI64,
            VirCheckedNeg,
            VirCheckedAdd,
            VirCheckedSub,
            VirCheckedMul,
            VirCheckedTruncDiv,
            VirCheckedTruncMod,
        ),
    ):
        return "i64"
    if isinstance(
        expr,
        (
            VirConstBool,
            VirBoolNot,
            VirEq,
            VirNe,
            VirLt,
            VirLe,
            VirGt,
            VirGe,
            VirShortAnd,
            VirShortOr,
            VirImplies,
        ),
    ):
        return "bool"
    if isinstance(expr, (VirVar, VirSelect)):
        return expr.type_name
    if isinstance(expr, VirCall):
        return expr.ret_type
    raise TypeCheckError(f"Unsupported VIR expression: {type(expr).__name__}")


# --- AST -> Typed VIR Lowering ---


class _SymbolTable:
    def __init__(self) -> None:
        self._next_id = 1
        self.symbols: list[VirSymbol] = []

    def alloc(self, source_name: str, type_name: str, *, mutable: bool = False) -> VirSymbol:
        sym = VirSymbol(id=self._next_id, source_name=source_name, type_name=type_name, mutable=mutable)
        self._next_id += 1
        self.symbols.append(sym)
        return sym


def _lower_expr(
    expr: Expr,
    env: dict[str, tuple[int, str]],
    fn_sigs: dict[str, tuple[tuple[str, ...], str, set[str]]],
    allowed_effects: set[str] | None,
    in_spec: bool,
) -> tuple[VirExpr, str]:
    if isinstance(expr, IntLit):
        return VirConstI64(expr.value), "i64"
    if isinstance(expr, BoolLit):
        return VirConstBool(expr.value), "bool"
    if isinstance(expr, Var):
        if expr.name not in env:
            raise TypeCheckError(f"Unknown variable {expr.name!r}")
        sym_id, ty = env[expr.name]
        return VirVar(sym_id=sym_id, type_name=ty), ty
    if isinstance(expr, UnaryOp):
        v_op, t = _lower_expr(expr.operand, env, fn_sigs, allowed_effects, in_spec)
        if expr.op == "-":
            if t != "i64":
                raise TypeCheckError(f"Unary '-' expects i64, got {t}")
            return VirCheckedNeg(v_op), "i64"
        if expr.op == "!":
            if t != "bool":
                raise TypeCheckError(f"Unary '!' expects bool, got {t}")
            return VirBoolNot(v_op), "bool"
        raise TypeCheckError(f"Unknown unary operator {expr.op!r}")
    if isinstance(expr, BinaryOp):
        v_l, lt = _lower_expr(expr.left, env, fn_sigs, allowed_effects, in_spec)
        v_r, rt = _lower_expr(expr.right, env, fn_sigs, allowed_effects, in_spec)
        op = expr.op
        if op in ("+", "-", "*", "/", "%"):
            if lt != "i64" or rt != "i64":
                raise TypeCheckError(f"Arithmetic {op!r} expects i64, got {lt}, {rt}")
            if op == "+":
                return VirCheckedAdd(v_l, v_r), "i64"
            if op == "-":
                return VirCheckedSub(v_l, v_r), "i64"
            if op == "*":
                return VirCheckedMul(v_l, v_r), "i64"
            if op == "/":
                return VirCheckedTruncDiv(v_l, v_r), "i64"
            return VirCheckedTruncMod(v_l, v_r), "i64"
        if op in ("<", "<=", ">", ">="):
            if lt != "i64" or rt != "i64":
                raise TypeCheckError(f"Comparison {op!r} expects i64, got {lt}, {rt}")
            if op == "<":
                return VirLt(v_l, v_r), "bool"
            if op == "<=":
                return VirLe(v_l, v_r), "bool"
            if op == ">":
                return VirGt(v_l, v_r), "bool"
            return VirGe(v_l, v_r), "bool"
        if op in ("==", "!="):
            if lt != rt:
                raise TypeCheckError(f"Equality {op!r} type mismatch: {lt} vs {rt}")
            return (VirEq(v_l, v_r) if op == "==" else VirNe(v_l, v_r)), "bool"
        if op in ("&&", "||", "=>"):
            if lt != "bool" or rt != "bool":
                raise TypeCheckError(f"Logical {op!r} expects bool, got {lt}, {rt}")
            if op == "&&":
                return VirShortAnd(v_l, v_r), "bool"
            if op == "||":
                return VirShortOr(v_l, v_r), "bool"
            return VirImplies(v_l, v_r), "bool"
        raise TypeCheckError(f"Unknown binary operator {op!r}")
    if isinstance(expr, IfExpr):
        v_c, ct = _lower_expr(expr.cond, env, fn_sigs, allowed_effects, in_spec)
        if ct != "bool":
            raise TypeCheckError(f"If expression condition must be bool, got {ct}")
        v_t, tt = _lower_expr(expr.then_expr, env, fn_sigs, allowed_effects, in_spec)
        v_e, et = _lower_expr(expr.else_expr, env, fn_sigs, allowed_effects, in_spec)
        if tt != et:
            raise TypeCheckError(f"If expression branches have mismatched types: {tt} vs {et}")
        return VirSelect(v_c, v_t, v_e, tt), tt
    if isinstance(expr, CallExpr):
        if in_spec:
            raise TypeCheckError(
                f"Function call {expr.callee!r} inside requires/ensures is not supported in Axiom v0.3"
            )
        if expr.callee not in fn_sigs:
            raise TypeCheckError(f"Unknown function {expr.callee!r}")
        param_types, ret_type, callee_effects = fn_sigs[expr.callee]
        if len(expr.args) != len(param_types):
            raise TypeCheckError(
                f"Call to {expr.callee!r} expects {len(param_types)} args, got {len(expr.args)}"
            )
        v_args: list[VirExpr] = []
        for idx, (arg, expected_t) in enumerate(zip(expr.args, param_types, strict=True)):
            v_arg, actual_t = _lower_expr(arg, env, fn_sigs, allowed_effects, in_spec)
            if actual_t != expected_t:
                raise TypeCheckError(
                    f"Argument {idx} to {expr.callee!r} expects {expected_t}, got {actual_t}"
                )
            v_args.append(v_arg)
        if allowed_effects is not None and not callee_effects.issubset(allowed_effects):
            missing = sorted(callee_effects - allowed_effects)
            raise TypeCheckError(
                f"Call to {expr.callee!r} requires undeclared effects: {missing}"
            )
        return VirCall(expr.callee, tuple(v_args), ret_type), ret_type

    raise TypeCheckError(f"Unsupported expression node: {type(expr).__name__}")


def _lower_stmts(
    stmts: tuple[Stmt, ...],
    env: dict[str, tuple[int, str]],
    ret_type: str,
    fn_sigs: dict[str, tuple[tuple[str, ...], str, set[str]]],
    allowed_effects: set[str],
    symtab: _SymbolTable,
) -> tuple[tuple[VirStmt, ...], bool]:
    """Type-checks and lowers statements to Typed VIR, resolving all shadowing into unique SymbolIds."""
    local_env = dict(env)
    out: list[VirStmt] = []
    guaranteed_return = False
    for stmt in stmts:
        if isinstance(stmt, LetStmt):
            v_val, vt = _lower_expr(stmt.value, local_env, fn_sigs, allowed_effects, in_spec=False)
            if stmt.type_name is not None:
                if stmt.type_name not in VALID_TYPES:
                    raise TypeCheckError(f"Unknown type {stmt.type_name!r}")
                if vt != stmt.type_name:
                    raise TypeCheckError(
                        f"Let binding {stmt.name!r} declared {stmt.type_name}, got {vt}"
                    )
            if stmt.name == "_discard":
                out.append(VirDiscard(v_val))
            else:
                sym = symtab.alloc(stmt.name, vt)
                local_env[stmt.name] = (sym.id, vt)
                out.append(VirBind(sym_id=sym.id, type_name=vt, value=v_val))
        elif isinstance(stmt, IfStmt):
            v_cond, ct = _lower_expr(stmt.cond, local_env, fn_sigs, allowed_effects, in_spec=False)
            if ct != "bool":
                raise TypeCheckError(f"If condition must be bool, got {ct}")
            v_then, then_ret = _lower_stmts(
                stmt.then_body, local_env, ret_type, fn_sigs, allowed_effects, symtab
            )
            if stmt.else_body:
                v_else, else_ret = _lower_stmts(
                    stmt.else_body, local_env, ret_type, fn_sigs, allowed_effects, symtab
                )
            else:
                v_else, else_ret = (), False
            out.append(VirBranch(cond=v_cond, then_body=v_then, else_body=v_else))
            if then_ret and else_ret:
                guaranteed_return = True
        elif isinstance(stmt, ReturnStmt):
            v_ret, rt = _lower_expr(stmt.value, local_env, fn_sigs, allowed_effects, in_spec=False)
            if rt != ret_type:
                raise TypeCheckError(f"Return type mismatch: expected {ret_type}, got {rt}")
            out.append(VirReturn(v_ret))
            guaranteed_return = True
        else:
            raise TypeCheckError(f"Unsupported statement node: {type(stmt).__name__}")
    return tuple(out), guaranteed_return


def lower_spec_to_vir(fn_spec: FnSpec) -> VirSpec:
    """Lowers a single validated `FnSpec` into an independent `VirSpec` with SymbolIds."""
    symtab = _SymbolTable()
    params: list[VirSymbol] = []
    param_env: dict[str, tuple[int, str]] = {}
    for p in fn_spec.params:
        sym = symtab.alloc(p.name, p.type_name, mutable=p.mutable)
        params.append(sym)
        param_env[p.name] = (sym.id, p.type_name)

    mod_ids: list[int] = []
    for mod in fn_spec.modifies:
        if mod not in param_env:
            raise TypeCheckError(f"modifies references unknown parameter {mod!r} in {fn_spec.name!r}")
        mod_ids.append(param_env[mod][0])

    v_reqs: list[VirExpr] = []
    for req in fn_spec.requires:
        v_r, t = _lower_expr(req, param_env, {}, allowed_effects=set(), in_spec=True)
        if t != "bool":
            raise TypeCheckError(f"requires clause in {fn_spec.name!r} must be bool, got {t}")
        v_reqs.append(v_r)

    ens_env = dict(param_env)
    ens_env["result"] = (RESULT_SYM_ID, fn_spec.ret_type)
    v_enss: list[VirExpr] = []
    for ens in fn_spec.ensures:
        v_e, t = _lower_expr(ens, ens_env, {}, allowed_effects=set(), in_spec=True)
        if t != "bool":
            raise TypeCheckError(f"ensures clause in {fn_spec.name!r} must be bool, got {t}")
        v_enss.append(v_e)

    return VirSpec(
        name=fn_spec.name,
        params=tuple(params),
        ret_type=fn_spec.ret_type,
        effects=fn_spec.effects,
        modifies=tuple(mod_ids),
        requires=tuple(v_reqs),
        ensures=tuple(v_enss),
    )


def check_spec_file(spec_file: SpecFile) -> dict[str, FnSpec]:
    """Validates all specifications in a .spec.ax file."""
    specs: dict[str, FnSpec] = {}
    for fn in spec_file.functions:
        if fn.name in specs:
            raise TypeCheckError(f"Duplicate specification for function {fn.name!r}")
        seen_params: set[str] = set()
        for p in fn.params:
            if p.name == "result":
                raise TypeCheckError(f"Parameter cannot be named 'result' in {fn.name!r}")
            if p.name in seen_params:
                raise TypeCheckError(f"Duplicate parameter {p.name!r} in {fn.name!r}")
            seen_params.add(p.name)
            if p.type_name not in VALID_TYPES:
                raise TypeCheckError(f"Unknown parameter type {p.type_name!r} in {fn.name!r}")
        if fn.ret_type not in VALID_TYPES:
            raise TypeCheckError(f"Unknown return type {fn.ret_type!r} in {fn.name!r}")
        specs[fn.name] = fn

    for fn in spec_file.functions:
        lower_spec_to_vir(fn)

    return specs


def _collect_vir_expr_callees(expr: VirExpr, out: set[str]) -> None:
    if isinstance(expr, VirCall):
        out.add(expr.callee)
        for arg in expr.args:
            _collect_vir_expr_callees(arg, out)
    elif isinstance(expr, (VirCheckedNeg, VirBoolNot)):
        _collect_vir_expr_callees(expr.operand, out)
    elif isinstance(
        expr,
        (
            VirCheckedAdd,
            VirCheckedSub,
            VirCheckedMul,
            VirCheckedTruncDiv,
            VirCheckedTruncMod,
            VirEq,
            VirNe,
            VirLt,
            VirLe,
            VirGt,
            VirGe,
            VirShortAnd,
            VirShortOr,
            VirImplies,
        ),
    ):
        _collect_vir_expr_callees(expr.left, out)
        _collect_vir_expr_callees(expr.right, out)
    elif isinstance(expr, VirSelect):
        _collect_vir_expr_callees(expr.cond, out)
        _collect_vir_expr_callees(expr.then_expr, out)
        _collect_vir_expr_callees(expr.else_expr, out)


def _collect_vir_stmt_callees(stmts: tuple[VirStmt, ...], out: set[str]) -> None:
    for stmt in stmts:
        if isinstance(stmt, (VirBind, VirDiscard, VirReturn)):
            _collect_vir_expr_callees(stmt.value, out)
        elif isinstance(stmt, VirBranch):
            _collect_vir_expr_callees(stmt.cond, out)
            _collect_vir_stmt_callees(stmt.then_body, out)
            _collect_vir_stmt_callees(stmt.else_body, out)


def _check_call_graph_soundness(vir_list: list[VerifiedFnIR]) -> None:
    """Fail-closed call-graph soundness check on Typed VIR:
    1. Every called function must have an implementation in .impl.ax (no unverified axioms).
    2. Call graph must be acyclic (rejects direct and mutual recursion until termination
       `decreases` measures are implemented).
    """
    impl_names = {fn.name for fn in vir_list}
    edges: dict[str, set[str]] = {}
    for fn in vir_list:
        callees: set[str] = set()
        _collect_vir_stmt_callees(fn.body, callees)
        for callee in sorted(callees):
            if callee not in impl_names:
                raise TypeCheckError(
                    f"Unsound call in {fn.name!r}: callee {callee!r} has a spec but no implementation in .impl.ax"
                )
        edges[fn.name] = callees

    state: dict[str, int] = dict.fromkeys(edges, 0)

    def dfs(node: str, stack: list[str]) -> None:
        state[node] = 1
        stack.append(node)
        for nxt in sorted(edges[node]):
            if state[nxt] == 1:
                cycle = " -> ".join([*stack[stack.index(nxt) :], nxt])
                raise TypeCheckError(
                    f"Unsound recursion cycle ({cycle}): recursive and mutually recursive calls "
                    f"are rejected until termination decreases measures are implemented"
                )
            if state[nxt] == 0:
                dfs(nxt, stack)
        stack.pop()
        state[node] = 2

    for name in sorted(edges):
        if state[name] == 0:
            dfs(name, [])


def lower_to_vir(spec_file: SpecFile, impl_file: ImplFile) -> list[VerifiedFnIR]:
    """Type-checks, effect-checks, and lowers spec + impl into independent Typed VIR."""
    specs = check_spec_file(spec_file)
    fn_sigs: dict[str, tuple[tuple[str, ...], str, set[str]]] = {
        name: (tuple(p.type_name for p in fn.params), fn.ret_type, set(fn.effects))
        for name, fn in specs.items()
    }

    vir_list: list[VerifiedFnIR] = []
    seen_impls: set[str] = set()

    for impl in impl_file.functions:
        if impl.name in seen_impls:
            raise TypeCheckError(f"Duplicate implementation for function {impl.name!r}")
        seen_impls.add(impl.name)

        if impl.name not in specs:
            raise TypeCheckError(
                f"Implementation {impl.name!r} has no corresponding specification in .spec.ax"
            )
        spec = specs[impl.name]

        if len(impl.params) != len(spec.params):
            raise TypeCheckError(f"Parameter count mismatch for {impl.name!r}")
        for ip, sp in zip(impl.params, spec.params, strict=True):
            if ip.type_name != sp.type_name:
                raise TypeCheckError(
                    f"Parameter type mismatch for {impl.name!r}: {ip.name}:{ip.type_name} vs {sp.name}:{sp.type_name}"
                )
            if ip.name != sp.name:
                raise TypeCheckError(
                    f"Parameter name mismatch for {impl.name!r}: impl has {ip.name!r}, spec has {sp.name!r}"
                )
        if impl.ret_type != spec.ret_type:
            raise TypeCheckError(
                f"Return type mismatch for {impl.name!r}: impl returns {impl.ret_type}, spec expects {spec.ret_type}"
            )

        spec_effects = set(spec.effects)
        impl_effects = set(impl.effects)
        if not impl_effects.issubset(spec_effects):
            extra = sorted(impl_effects - spec_effects)
            raise TypeCheckError(
                f"Effect violation in {impl.name!r}: implementation requires undeclared effects {extra}"
            )

        if impl.ensures:
            raise TypeCheckError(
                f"SIS violation in {impl.name!r}: implementations cannot define ensures clauses"
            )

        symtab = _SymbolTable()
        param_syms: list[VirSymbol] = []
        param_env: dict[str, tuple[int, str]] = {}
        for p in spec.params:
            sym = symtab.alloc(p.name, p.type_name, mutable=p.mutable)
            param_syms.append(sym)
            param_env[p.name] = (sym.id, p.type_name)

        mod_ids = tuple(param_env[m][0] for m in spec.modifies)

        v_spec_reqs: list[VirExpr] = []
        for req in spec.requires:
            vr, _ = _lower_expr(req, param_env, {}, allowed_effects=set(), in_spec=True)
            v_spec_reqs.append(vr)

        ens_env = dict(param_env)
        ens_env["result"] = (RESULT_SYM_ID, spec.ret_type)
        v_spec_enss: list[VirExpr] = []
        for ens in spec.ensures:
            ve, _ = _lower_expr(ens, ens_env, {}, allowed_effects=set(), in_spec=True)
            v_spec_enss.append(ve)

        v_impl_reqs: list[VirExpr] = []
        for req in impl.requires:
            vr, t = _lower_expr(req, param_env, fn_sigs, allowed_effects=set(), in_spec=True)
            if t != "bool":
                raise TypeCheckError(f"impl requires in {impl.name!r} must be bool, got {t}")
            v_impl_reqs.append(vr)

        v_body, returns_all_paths = _lower_stmts(
            impl.body, param_env, impl.ret_type, fn_sigs, impl_effects, symtab
        )
        if not returns_all_paths:
            raise TypeCheckError(f"Function {impl.name!r} does not return a value on all paths")

        vir_list.append(
            VerifiedFnIR(
                name=impl.name,
                params=tuple(param_syms),
                symbols=tuple(symtab.symbols),
                ret_type=spec.ret_type,
                spec_effects=spec.effects,
                impl_effects=impl.effects,
                modifies=mod_ids,
                requires=tuple(v_spec_reqs),
                ensures=tuple(v_spec_enss),
                impl_requires=tuple(v_impl_reqs),
                body=v_body,
            )
        )

    _check_call_graph_soundness(vir_list)
    return vir_list
