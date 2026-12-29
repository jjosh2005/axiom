"""Static type checking, effect checking, and Typed Verification IR (VIR)."""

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
    Param,
    ReturnStmt,
    SpecFile,
    Stmt,
    UnaryOp,
    Var,
)

VALID_TYPES = {"i64", "bool"}


class TypeCheckError(Exception):
    pass


@dataclass(frozen=True)
class VerifiedFnIR:
    name: str
    params: tuple[Param, ...]
    ret_type: str
    spec_effects: tuple[str, ...]
    impl_effects: tuple[str, ...]
    modifies: tuple[str, ...]
    requires: tuple[Expr, ...]
    ensures: tuple[Expr, ...]
    impl_requires: tuple[Expr, ...]
    impl_ensures: tuple[Expr, ...]
    body: tuple[Stmt, ...]


def _check_expr(
    expr: Expr,
    env: dict[str, str],
    fn_sigs: dict[str, tuple[tuple[str, ...], str, set[str]]],
    allowed_effects: set[str] | None,
    in_spec: bool,
) -> str:
    if isinstance(expr, IntLit):
        return "i64"
    if isinstance(expr, BoolLit):
        return "bool"
    if isinstance(expr, Var):
        if expr.name not in env:
            raise TypeCheckError(f"Unknown variable {expr.name!r}")
        return env[expr.name]
    if isinstance(expr, UnaryOp):
        t = _check_expr(expr.operand, env, fn_sigs, allowed_effects, in_spec)
        if expr.op == "-":
            if t != "i64":
                raise TypeCheckError(f"Unary '-' expects i64, got {t}")
            return "i64"
        if expr.op == "!":
            if t != "bool":
                raise TypeCheckError(f"Unary '!' expects bool, got {t}")
            return "bool"
        raise TypeCheckError(f"Unknown unary operator {expr.op!r}")
    if isinstance(expr, BinaryOp):
        lt = _check_expr(expr.left, env, fn_sigs, allowed_effects, in_spec)
        rt = _check_expr(expr.right, env, fn_sigs, allowed_effects, in_spec)
        if expr.op in ("+", "-", "*", "/", "%"):
            if lt != "i64" or rt != "i64":
                raise TypeCheckError(f"Arithmetic {expr.op!r} expects i64, got {lt}, {rt}")
            return "i64"
        if expr.op in ("<", "<=", ">", ">="):
            if lt != "i64" or rt != "i64":
                raise TypeCheckError(f"Comparison {expr.op!r} expects i64, got {lt}, {rt}")
            return "bool"
        if expr.op in ("==", "!="):
            if lt != rt:
                raise TypeCheckError(f"Equality {expr.op!r} type mismatch: {lt} vs {rt}")
            return "bool"
        if expr.op in ("&&", "||", "=>"):
            if lt != "bool" or rt != "bool":
                raise TypeCheckError(f"Logical {expr.op!r} expects bool, got {lt}, {rt}")
            return "bool"
        raise TypeCheckError(f"Unknown binary operator {expr.op!r}")
    if isinstance(expr, IfExpr):
        ct = _check_expr(expr.cond, env, fn_sigs, allowed_effects, in_spec)
        if ct != "bool":
            raise TypeCheckError(f"If expression condition must be bool, got {ct}")
        tt = _check_expr(expr.then_expr, env, fn_sigs, allowed_effects, in_spec)
        et = _check_expr(expr.else_expr, env, fn_sigs, allowed_effects, in_spec)
        if tt != et:
            raise TypeCheckError(f"If expression branches have mismatched types: {tt} vs {et}")
        return tt
    if isinstance(expr, CallExpr):
        if in_spec:
            raise TypeCheckError(
                f"Function call {expr.callee!r} inside requires/ensures is not supported in Axiom v0.2"
            )
        if expr.callee not in fn_sigs:
            raise TypeCheckError(f"Unknown function {expr.callee!r}")
        param_types, ret_type, callee_effects = fn_sigs[expr.callee]
        if len(expr.args) != len(param_types):
            raise TypeCheckError(
                f"Call to {expr.callee!r} expects {len(param_types)} args, got {len(expr.args)}"
            )
        for idx, (arg, expected_t) in enumerate(zip(expr.args, param_types, strict=True)):
            actual_t = _check_expr(arg, env, fn_sigs, allowed_effects, in_spec)
            if actual_t != expected_t:
                raise TypeCheckError(
                    f"Argument {idx} to {expr.callee!r} expects {expected_t}, got {actual_t}"
                )
        if in_spec and callee_effects:
            raise TypeCheckError(
                f"Specification expression cannot call effectful function {expr.callee!r} "
                f"(needs {sorted(callee_effects)})"
            )
        if allowed_effects is not None and not callee_effects.issubset(allowed_effects):
            missing = sorted(callee_effects - allowed_effects)
            raise TypeCheckError(
                f"Call to {expr.callee!r} requires undeclared effects: {missing}"
            )
        return ret_type

    raise TypeCheckError(f"Unsupported expression node: {type(expr).__name__}")


def _check_stmts(
    stmts: tuple[Stmt, ...],
    env: dict[str, str],
    ret_type: str,
    fn_sigs: dict[str, tuple[tuple[str, ...], str, set[str]]],
    allowed_effects: set[str],
) -> bool:
    """Type-checks statements and returns True if all paths return."""
    local_env = dict(env)
    guaranteed_return = False
    for stmt in stmts:
        if isinstance(stmt, LetStmt):
            vt = _check_expr(stmt.value, local_env, fn_sigs, allowed_effects, in_spec=False)
            if stmt.type_name is not None:
                if stmt.type_name not in VALID_TYPES:
                    raise TypeCheckError(f"Unknown type {stmt.type_name!r}")
                if vt != stmt.type_name:
                    raise TypeCheckError(
                        f"Let binding {stmt.name!r} declared {stmt.type_name}, got {vt}"
                    )
            local_env[stmt.name] = vt
        elif isinstance(stmt, IfStmt):
            ct = _check_expr(stmt.cond, local_env, fn_sigs, allowed_effects, in_spec=False)
            if ct != "bool":
                raise TypeCheckError(f"If condition must be bool, got {ct}")
            then_ret = _check_stmts(stmt.then_body, local_env, ret_type, fn_sigs, allowed_effects)
            else_ret = (
                _check_stmts(stmt.else_body, local_env, ret_type, fn_sigs, allowed_effects)
                if stmt.else_body
                else False
            )
            if then_ret and else_ret:
                guaranteed_return = True
        elif isinstance(stmt, ReturnStmt):
            rt = _check_expr(stmt.value, local_env, fn_sigs, allowed_effects, in_spec=False)
            if rt != ret_type:
                raise TypeCheckError(f"Return type mismatch: expected {ret_type}, got {rt}")
            guaranteed_return = True
        else:
            raise TypeCheckError(f"Unsupported statement node: {type(stmt).__name__}")
    return guaranteed_return


def check_spec_file(spec_file: SpecFile) -> dict[str, FnSpec]:
    """Validates all specifications in a .spec.ax file."""
    specs: dict[str, FnSpec] = {}
    fn_sigs: dict[str, tuple[tuple[str, ...], str, set[str]]] = {}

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
        fn_sigs[fn.name] = (
            tuple(p.type_name for p in fn.params),
            fn.ret_type,
            set(fn.effects),
        )

    for fn in spec_file.functions:
        param_env = {p.name: p.type_name for p in fn.params}
        for mod in fn.modifies:
            if mod not in param_env:
                raise TypeCheckError(f"modifies references unknown parameter {mod!r} in {fn.name!r}")
        for req in fn.requires:
            t = _check_expr(req, param_env, fn_sigs, allowed_effects=set(), in_spec=True)
            if t != "bool":
                raise TypeCheckError(f"requires clause in {fn.name!r} must be bool, got {t}")
        ens_env = dict(param_env)
        ens_env["result"] = fn.ret_type
        for ens in fn.ensures:
            t = _check_expr(ens, ens_env, fn_sigs, allowed_effects=set(), in_spec=True)
            if t != "bool":
                raise TypeCheckError(f"ensures clause in {fn.name!r} must be bool, got {t}")

    return specs


def _collect_expr_callees(expr: Expr, out: set[str]) -> None:
    if isinstance(expr, CallExpr):
        out.add(expr.callee)
        for arg in expr.args:
            _collect_expr_callees(arg, out)
    elif isinstance(expr, UnaryOp):
        _collect_expr_callees(expr.operand, out)
    elif isinstance(expr, BinaryOp):
        _collect_expr_callees(expr.left, out)
        _collect_expr_callees(expr.right, out)
    elif isinstance(expr, IfExpr):
        _collect_expr_callees(expr.cond, out)
        _collect_expr_callees(expr.then_expr, out)
        _collect_expr_callees(expr.else_expr, out)


def _collect_stmt_callees(stmts: tuple[Stmt, ...], out: set[str]) -> None:
    for stmt in stmts:
        if isinstance(stmt, (LetStmt, ReturnStmt)):
            _collect_expr_callees(stmt.value, out)
        elif isinstance(stmt, IfStmt):
            _collect_expr_callees(stmt.cond, out)
            _collect_stmt_callees(stmt.then_body, out)
            _collect_stmt_callees(stmt.else_body, out)


def _check_call_graph_soundness(vir_list: list[VerifiedFnIR]) -> None:
    """Fail-closed call-graph soundness check:
    1. Every called function must have an implementation in .impl.ax (no unverified axioms).
    2. Call graph must be acyclic (rejects direct and mutual recursion until termination
       `decreases` measures are implemented).
    """
    impl_names = {fn.name for fn in vir_list}
    edges: dict[str, set[str]] = {}
    for fn in vir_list:
        callees: set[str] = set()
        _collect_stmt_callees(fn.body, callees)
        for callee in sorted(callees):
            if callee not in impl_names:
                raise TypeCheckError(
                    f"Unsound call in {fn.name!r}: callee {callee!r} has a spec but no implementation in .impl.ax"
                )
        edges[fn.name] = callees

    # 3-color DFS: 0 = unvisited, 1 = visiting, 2 = done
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
    """Type-checks, effect-checks, and lowers spec + impl into Typed VIR."""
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

        # Signature match check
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

        # Effect subtyping check: E_impl <= E_spec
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
        # Check any impl-level contracts (if present) for well-typedness
        param_env = {p.name: p.type_name for p in impl.params}
        for req in impl.requires:
            t = _check_expr(req, param_env, fn_sigs, allowed_effects=set(), in_spec=True)
            if t != "bool":
                raise TypeCheckError(f"impl requires in {impl.name!r} must be bool, got {t}")
        ens_env = dict(param_env)
        ens_env["result"] = impl.ret_type
        for ens in impl.ensures:
            t = _check_expr(ens, ens_env, fn_sigs, allowed_effects=set(), in_spec=True)
            if t != "bool":
                raise TypeCheckError(f"impl ensures in {impl.name!r} must be bool, got {t}")

        # Body type and return coverage check
        returns_all_paths = _check_stmts(impl.body, param_env, impl.ret_type, fn_sigs, impl_effects)
        if not returns_all_paths:
            raise TypeCheckError(f"Function {impl.name!r} does not return a value on all paths")

        vir_list.append(
            VerifiedFnIR(
                name=impl.name,
                params=spec.params,
                ret_type=spec.ret_type,
                spec_effects=spec.effects,
                impl_effects=impl.effects,
                modifies=spec.modifies,
                requires=spec.requires,
                ensures=spec.ensures,
                impl_requires=impl.requires,
                impl_ensures=impl.ensures,
                body=impl.body,
            )
        )

    _check_call_graph_soundness(vir_list)
    return vir_list
