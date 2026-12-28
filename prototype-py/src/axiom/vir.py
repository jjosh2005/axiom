"""Static type checking, effect checking, and Typed Verification IR (VIR)."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Optional, Set, Tuple

from .ast_nodes import (
    BinaryOp,
    BoolLit,
    CallExpr,
    Expr,
    FnImpl,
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
    params: Tuple[Param, ...]
    ret_type: str
    spec_effects: Tuple[str, ...]
    impl_effects: Tuple[str, ...]
    modifies: Tuple[str, ...]
    requires: Tuple[Expr, ...]
    ensures: Tuple[Expr, ...]
    impl_requires: Tuple[Expr, ...]
    impl_ensures: Tuple[Expr, ...]
    body: Tuple[Stmt, ...]


def _check_expr(
    expr: Expr,
    env: Dict[str, str],
    fn_sigs: Dict[str, Tuple[Tuple[str, ...], str, Set[str]]],
    allowed_effects: Optional[Set[str]],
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
        for idx, (arg, expected_t) in enumerate(zip(expr.args, param_types)):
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
    stmts: Tuple[Stmt, ...],
    env: Dict[str, str],
    ret_type: str,
    fn_sigs: Dict[str, Tuple[Tuple[str, ...], str, Set[str]]],
    allowed_effects: Set[str],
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


def check_spec_file(spec_file: SpecFile) -> Dict[str, FnSpec]:
    """Validates all specifications in a .spec.ax file."""
    specs: Dict[str, FnSpec] = {}
    fn_sigs: Dict[str, Tuple[Tuple[str, ...], str, Set[str]]] = {}

    for fn in spec_file.functions:
        if fn.name in specs:
            raise TypeCheckError(f"Duplicate specification for function {fn.name!r}")
        seen_params: Set[str] = set()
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


def lower_to_vir(spec_file: SpecFile, impl_file: ImplFile) -> List[VerifiedFnIR]:
    """Type-checks, effect-checks, and lowers spec + impl into Typed VIR."""
    specs = check_spec_file(spec_file)
    fn_sigs: Dict[str, Tuple[Tuple[str, ...], str, Set[str]]] = {
        name: (tuple(p.type_name for p in fn.params), fn.ret_type, set(fn.effects))
        for name, fn in specs.items()
    }

    vir_list: List[VerifiedFnIR] = []
    seen_impls: Set[str] = set()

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
        for ip, sp in zip(impl.params, spec.params):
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

    return vir_list
