"""Independent executable interpreter over Axiom's Typed Verification IR (VIR).

Executes `VerifiedFnIR` directly using compiler-allocated `SymbolId`s with exact
checked 64-bit signed integer arithmetic, hardware-faithful truncating division
and remainder, and short-circuit boolean evaluation. Completely independent of
the AST parser and SMT VC generator.
"""

from __future__ import annotations

from .parser import I64_MAX, I64_MIN
from .vir import (
    RESULT_SYM_ID,
    VerifiedFnIR,
    VirBind,
    VirBoolNot,
    VirBranch,
    VirCall,
    VirCheckedAdd,
    VirCheckedMul,
    VirCheckedNeg,
    VirCheckedSub,
    VirCheckedTruncDiv,
    VirCheckedTruncMod,
    VirConstBool,
    VirConstI64,
    VirDiscard,
    VirEq,
    VirExpr,
    VirGe,
    VirGt,
    VirImplies,
    VirLe,
    VirLt,
    VirNe,
    VirReturn,
    VirSelect,
    VirShortAnd,
    VirShortOr,
    VirStmt,
    VirVar,
)

VirValue = int | bool


class VirRuntimeTrap(Exception):
    """Raised when concrete Typed VIR evaluation triggers a checked i64 trap."""


class VirPreconditionTrap(Exception):
    """Raised when concrete Typed VIR evaluation calls a callee violating its `requires`."""


def _check_i64(val: int, op: str) -> int:
    if val < I64_MIN or val > I64_MAX:
        raise VirRuntimeTrap(f"i64 overflow in {op}: {val}")
    return val


def _trunc_div(a: int, b: int, *, checked: bool) -> int:
    if b == 0:
        raise VirRuntimeTrap("div_by_zero")
    if checked and a == I64_MIN and b == -1:
        raise VirRuntimeTrap("div_overflow")
    q = abs(a) // abs(b)
    return -q if (a < 0) ^ (b < 0) else q


def _trunc_mod(a: int, b: int, *, checked: bool) -> int:
    if b == 0:
        raise VirRuntimeTrap("mod_by_zero")
    if checked and a == I64_MIN and b == -1:
        raise VirRuntimeTrap("mod_overflow")
    return a - _trunc_div(a, b, checked=checked) * b


def _as_int(v: VirValue, ctx: str) -> int:
    if isinstance(v, bool) or not isinstance(v, int):
        raise TypeError(f"Expected i64 in {ctx}, got {type(v).__name__}")
    return v


def _as_bool(v: VirValue, ctx: str) -> bool:
    if not isinstance(v, bool):
        raise TypeError(f"Expected bool in {ctx}, got {type(v).__name__}")
    return v


def eval_vir_expr(
    expr: VirExpr,
    env: dict[int, VirValue],
    vir_fns: dict[str, VerifiedFnIR],
    *,
    checked: bool = True,
    enforce_callee_preconds: bool = False,
) -> VirValue:
    """Evaluates a Typed VIR expression keyed solely by `SymbolId`."""
    if isinstance(expr, VirConstI64):
        return _check_i64(expr.value, "const") if checked else expr.value
    if isinstance(expr, VirConstBool):
        return expr.value
    if isinstance(expr, VirVar):
        return env[expr.sym_id]
    if isinstance(expr, VirCheckedNeg):
        iv = _as_int(
            eval_vir_expr(
                expr.operand, env, vir_fns, checked=checked, enforce_callee_preconds=enforce_callee_preconds
            ),
            "neg",
        )
        return _check_i64(-iv, "neg") if checked else -iv
    if isinstance(expr, VirBoolNot):
        bv = _as_bool(
            eval_vir_expr(
                expr.operand, env, vir_fns, checked=checked, enforce_callee_preconds=enforce_callee_preconds
            ),
            "not",
        )
        return not bv
    if isinstance(expr, VirShortAnd):
        lv = _as_bool(
            eval_vir_expr(
                expr.left, env, vir_fns, checked=checked, enforce_callee_preconds=enforce_callee_preconds
            ),
            "&&",
        )
        if not lv:
            return False
        return _as_bool(
            eval_vir_expr(
                expr.right, env, vir_fns, checked=checked, enforce_callee_preconds=enforce_callee_preconds
            ),
            "&&",
        )
    if isinstance(expr, VirShortOr):
        lv = _as_bool(
            eval_vir_expr(
                expr.left, env, vir_fns, checked=checked, enforce_callee_preconds=enforce_callee_preconds
            ),
            "||",
        )
        if lv:
            return True
        return _as_bool(
            eval_vir_expr(
                expr.right, env, vir_fns, checked=checked, enforce_callee_preconds=enforce_callee_preconds
            ),
            "||",
        )
    if isinstance(expr, VirImplies):
        lv = _as_bool(
            eval_vir_expr(
                expr.left, env, vir_fns, checked=checked, enforce_callee_preconds=enforce_callee_preconds
            ),
            "=>",
        )
        if not lv:
            return True
        return _as_bool(
            eval_vir_expr(
                expr.right, env, vir_fns, checked=checked, enforce_callee_preconds=enforce_callee_preconds
            ),
            "=>",
        )
    if isinstance(expr, VirSelect):
        cv = _as_bool(
            eval_vir_expr(
                expr.cond, env, vir_fns, checked=checked, enforce_callee_preconds=enforce_callee_preconds
            ),
            "select",
        )
        branch = expr.then_expr if cv else expr.else_expr
        return eval_vir_expr(
            branch, env, vir_fns, checked=checked, enforce_callee_preconds=enforce_callee_preconds
        )
    if isinstance(expr, VirCall):
        args = [
            eval_vir_expr(
                a, env, vir_fns, checked=checked, enforce_callee_preconds=enforce_callee_preconds
            )
            for a in expr.args
        ]
        callee_ir = vir_fns[expr.callee]
        if enforce_callee_preconds and not check_vir_preconditions(callee_ir, args):
            raise VirPreconditionTrap(f"Callee {expr.callee!r} precondition violated for {args}")
        return eval_vir_function(
            callee_ir, args, vir_fns, enforce_callee_preconds=enforce_callee_preconds
        )

    # Eager binary ops
    if isinstance(expr, (VirEq, VirNe)):
        lv_any = eval_vir_expr(
            expr.left, env, vir_fns, checked=checked, enforce_callee_preconds=enforce_callee_preconds
        )
        rv_any = eval_vir_expr(
            expr.right, env, vir_fns, checked=checked, enforce_callee_preconds=enforce_callee_preconds
        )
        eq = type(lv_any) is type(rv_any) and lv_any == rv_any
        return eq if isinstance(expr, VirEq) else not eq

    if isinstance(
        expr,
        (
            VirCheckedAdd,
            VirCheckedSub,
            VirCheckedMul,
            VirCheckedTruncDiv,
            VirCheckedTruncMod,
            VirLt,
            VirLe,
            VirGt,
            VirGe,
        ),
    ):
        li = _as_int(
            eval_vir_expr(
                expr.left, env, vir_fns, checked=checked, enforce_callee_preconds=enforce_callee_preconds
            ),
            type(expr).__name__,
        )
        ri = _as_int(
            eval_vir_expr(
                expr.right, env, vir_fns, checked=checked, enforce_callee_preconds=enforce_callee_preconds
            ),
            type(expr).__name__,
        )
        if isinstance(expr, VirCheckedAdd):
            return _check_i64(li + ri, "+") if checked else (li + ri)
        if isinstance(expr, VirCheckedSub):
            return _check_i64(li - ri, "-") if checked else (li - ri)
        if isinstance(expr, VirCheckedMul):
            return _check_i64(li * ri, "*") if checked else (li * ri)
        if isinstance(expr, VirCheckedTruncDiv):
            return _trunc_div(li, ri, checked=checked)
        if isinstance(expr, VirCheckedTruncMod):
            return _trunc_mod(li, ri, checked=checked)
        if isinstance(expr, VirLt):
            return li < ri
        if isinstance(expr, VirLe):
            return li <= ri
        if isinstance(expr, VirGt):
            return li > ri
        return li >= ri

    raise ValueError(f"Unsupported VIR expression: {type(expr).__name__}")


def _eval_vir_stmts(
    stmts: tuple[VirStmt, ...],
    env: dict[int, VirValue],
    vir_fns: dict[str, VerifiedFnIR],
    *,
    enforce_callee_preconds: bool,
) -> tuple[bool, VirValue | None]:
    local_env = dict(env)
    for stmt in stmts:
        if isinstance(stmt, VirBind):
            local_env[stmt.sym_id] = eval_vir_expr(
                stmt.value,
                local_env,
                vir_fns,
                checked=True,
                enforce_callee_preconds=enforce_callee_preconds,
            )
        elif isinstance(stmt, VirDiscard):
            eval_vir_expr(
                stmt.value,
                local_env,
                vir_fns,
                checked=True,
                enforce_callee_preconds=enforce_callee_preconds,
            )
        elif isinstance(stmt, VirReturn):
            return True, eval_vir_expr(
                stmt.value,
                local_env,
                vir_fns,
                checked=True,
                enforce_callee_preconds=enforce_callee_preconds,
            )
        elif isinstance(stmt, VirBranch):
            cond = _as_bool(
                eval_vir_expr(
                    stmt.cond,
                    local_env,
                    vir_fns,
                    checked=True,
                    enforce_callee_preconds=enforce_callee_preconds,
                ),
                "branch",
            )
            branch = stmt.then_body if cond else stmt.else_body
            returned, ret_val = _eval_vir_stmts(
                branch, local_env, vir_fns, enforce_callee_preconds=enforce_callee_preconds
            )
            if returned:
                return True, ret_val
        else:
            raise ValueError(f"Unsupported VIR statement: {type(stmt).__name__}")
    return False, None


def eval_vir_function(
    fn_ir: VerifiedFnIR,
    args: list[VirValue],
    vir_fns: dict[str, VerifiedFnIR],
    *,
    enforce_callee_preconds: bool = False,
) -> VirValue:
    """Executes a Typed VIR function concretely using unique `SymbolId` bindings."""
    if len(args) != len(fn_ir.params):
        raise ValueError(f"{fn_ir.name} expects {len(fn_ir.params)} args, got {len(args)}")
    env: dict[int, VirValue] = {}
    for sym, val in zip(fn_ir.params, args, strict=True):
        if sym.type_name == "i64":
            env[sym.id] = _check_i64(_as_int(val, sym.source_name), f"arg {sym.source_name}")
        else:
            env[sym.id] = _as_bool(val, sym.source_name)
    returned, ret_val = _eval_vir_stmts(
        fn_ir.body, env, vir_fns, enforce_callee_preconds=enforce_callee_preconds
    )
    if not returned or ret_val is None:
        raise RuntimeError(f"VIR function {fn_ir.name!r} exited without returning")
    return ret_val


def check_vir_preconditions(fn_ir: VerifiedFnIR, args: list[VirValue]) -> bool:
    env: dict[int, VirValue] = {sym.id: v for sym, v in zip(fn_ir.params, args, strict=True)}
    return all(_as_bool(eval_vir_expr(req, env, {}, checked=False), "requires") for req in fn_ir.requires)


def check_vir_postconditions(fn_ir: VerifiedFnIR, args: list[VirValue], result: VirValue) -> bool:
    env: dict[int, VirValue] = {sym.id: v for sym, v in zip(fn_ir.params, args, strict=True)}
    env[RESULT_SYM_ID] = result
    return all(_as_bool(eval_vir_expr(ens, env, {}, checked=False), "ensures") for ens in fn_ir.ensures)
