"""Small executable reference operational semantics for Axiom v0.3.

Provides an independent, concrete ground-truth interpreter over the Axiom AST
with exact checked 64-bit signed integer arithmetic, hardware-faithful truncating
division/remainder, short-circuit logical evaluation, and lexical block scoping.
Used to differentially audit Axiom's source-to-SMT VC generator.
"""

from __future__ import annotations

from .ast_nodes import (
    BinaryOp,
    BoolLit,
    CallExpr,
    Expr,
    FnImpl,
    FnSpec,
    IfExpr,
    IfStmt,
    IntLit,
    LetStmt,
    ReturnStmt,
    Stmt,
    UnaryOp,
    Var,
)
from .parser import I64_MAX, I64_MIN

Value = int | bool


class RuntimeTrap(Exception):
    """Raised when concrete execution triggers a checked i64 trap (overflow or div/mod-by-zero)."""


def _check_i64(val: int, op: str) -> int:
    if val < I64_MIN or val > I64_MAX:
        raise RuntimeTrap(f"i64 overflow in {op}: {val}")
    return val


def exact_trunc_div(a: int, b: int) -> int:
    """Exact arbitrary-precision truncating-toward-zero integer division (no float64 loss)."""
    if b == 0:
        raise RuntimeTrap("div_by_zero")
    if a == I64_MIN and b == -1:
        raise RuntimeTrap("div_overflow")
    q = abs(a) // abs(b)
    return -q if (a < 0) ^ (b < 0) else q


def exact_trunc_mod(a: int, b: int) -> int:
    """Exact truncating-toward-zero remainder matching hardware IDIV / Blood `%`."""
    if b == 0:
        raise RuntimeTrap("mod_by_zero")
    if a == I64_MIN and b == -1:
        raise RuntimeTrap("mod_overflow")
    q = exact_trunc_div(a, b)
    return a - q * b


def _expect_int(val: Value, ctx: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TypeError(f"Expected i64 in {ctx}, got {type(val).__name__}")
    return val


def _expect_bool(val: Value, ctx: str) -> bool:
    if not isinstance(val, bool):
        raise TypeError(f"Expected bool in {ctx}, got {type(val).__name__}")
    return val


def eval_expr(
    expr: Expr,
    env: dict[str, Value],
    impls: dict[str, FnImpl],
    *,
    checked: bool = True,
) -> Value:
    """Evaluates an Axiom expression under exact operational (`checked=True`) or spec (`checked=False`) semantics."""
    if isinstance(expr, IntLit):
        return _check_i64(expr.value, "literal") if checked else expr.value
    if isinstance(expr, BoolLit):
        return expr.value
    if isinstance(expr, Var):
        return env[expr.name]
    if isinstance(expr, UnaryOp):
        v = eval_expr(expr.operand, env, impls, checked=checked)
        if expr.op == "-":
            iv = _expect_int(v, "unary -")
            res = -iv
            return _check_i64(res, "negation") if checked else res
        if expr.op == "!":
            return not _expect_bool(v, "unary !")
        raise ValueError(f"Unknown unary op: {expr.op}")
    if isinstance(expr, BinaryOp):
        op = expr.op
        # Exact short-circuit logical evaluation
        if op == "&&":
            lhs_b = _expect_bool(eval_expr(expr.left, env, impls, checked=checked), "&&")
            if not lhs_b:
                return False
            return _expect_bool(eval_expr(expr.right, env, impls, checked=checked), "&&")
        if op == "||":
            lhs_b = _expect_bool(eval_expr(expr.left, env, impls, checked=checked), "||")
            if lhs_b:
                return True
            return _expect_bool(eval_expr(expr.right, env, impls, checked=checked), "||")
        if op == "=>":
            lhs_b = _expect_bool(eval_expr(expr.left, env, impls, checked=checked), "=>")
            if not lhs_b:
                return True
            return _expect_bool(eval_expr(expr.right, env, impls, checked=checked), "=>")

        lhs = eval_expr(expr.left, env, impls, checked=checked)
        rhs = eval_expr(expr.right, env, impls, checked=checked)
        if op == "==":
            return type(lhs) is type(rhs) and lhs == rhs
        if op == "!=":
            return not (type(lhs) is type(rhs) and lhs == rhs)

        li = _expect_int(lhs, op)
        ri = _expect_int(rhs, op)
        if op == "+":
            return _check_i64(li + ri, "+") if checked else (li + ri)
        if op == "-":
            return _check_i64(li - ri, "-") if checked else (li - ri)
        if op == "*":
            return _check_i64(li * ri, "*") if checked else (li * ri)
        if op == "/":
            if not checked:
                if ri == 0:
                    raise RuntimeTrap("div_by_zero")
                q = abs(li) // abs(ri)
                return -q if (li < 0) ^ (ri < 0) else q
            return exact_trunc_div(li, ri)
        if op == "%":
            if not checked:
                if ri == 0:
                    raise RuntimeTrap("mod_by_zero")
                q = abs(li) // abs(ri)
                q_signed = -q if (li < 0) ^ (ri < 0) else q
                return li - q_signed * ri
            return exact_trunc_mod(li, ri)
        if op == "<":
            return li < ri
        if op == "<=":
            return li <= ri
        if op == ">":
            return li > ri
        if op == ">=":
            return li >= ri
        raise ValueError(f"Unknown binary op: {op}")
    if isinstance(expr, IfExpr):
        cond = _expect_bool(eval_expr(expr.cond, env, impls, checked=checked), "if expr")
        branch = expr.then_expr if cond else expr.else_expr
        return eval_expr(branch, env, impls, checked=checked)
    if isinstance(expr, CallExpr):
        if expr.callee not in impls:
            raise KeyError(f"No concrete implementation for callee {expr.callee!r}")
        arg_vals = [eval_expr(a, env, impls, checked=checked) for a in expr.args]
        return eval_function(impls[expr.callee], arg_vals, impls)
    raise ValueError(f"Unsupported expression: {type(expr).__name__}")


def _eval_stmts(
    stmts: tuple[Stmt, ...],
    env: dict[str, Value],
    impls: dict[str, FnImpl],
) -> tuple[bool, Value | None]:
    local_env = dict(env)
    for stmt in stmts:
        if isinstance(stmt, LetStmt):
            val = eval_expr(stmt.value, local_env, impls, checked=True)
            if stmt.name != "_discard":
                local_env[stmt.name] = val
        elif isinstance(stmt, ReturnStmt):
            return True, eval_expr(stmt.value, local_env, impls, checked=True)
        elif isinstance(stmt, IfStmt):
            cond = _expect_bool(eval_expr(stmt.cond, local_env, impls, checked=True), "if stmt")
            branch = stmt.then_body if cond else stmt.else_body
            returned, ret_val = _eval_stmts(branch, local_env, impls)
            if returned:
                return True, ret_val
        else:
            raise ValueError(f"Unsupported statement: {type(stmt).__name__}")
    return False, None


def eval_function(
    fn_impl: FnImpl,
    args: list[Value],
    impls: dict[str, FnImpl],
) -> Value:
    """Executes an Axiom function implementation concretely under checked i64 semantics."""
    if len(args) != len(fn_impl.params):
        raise ValueError(f"{fn_impl.name} expects {len(fn_impl.params)} args, got {len(args)}")
    env: dict[str, Value] = {}
    for param, val in zip(fn_impl.params, args, strict=True):
        if param.type_name == "i64":
            env[param.name] = _check_i64(_expect_int(val, param.name), f"arg {param.name}")
        elif param.type_name == "bool":
            env[param.name] = _expect_bool(val, param.name)
        else:
            raise ValueError(f"Unsupported param type: {param.type_name}")
    returned, ret_val = _eval_stmts(fn_impl.body, env, impls)
    if not returned or ret_val is None:
        raise RuntimeError(f"Function {fn_impl.name!r} exited without returning")
    return ret_val


def check_preconditions_concrete(fn_spec: FnSpec, args: list[Value]) -> bool:
    """Evaluates whether concrete `args` satisfy all `requires` clauses of `fn_spec`."""
    env: dict[str, Value] = {p.name: v for p, v in zip(fn_spec.params, args, strict=True)}
    for req in fn_spec.requires:
        if not _expect_bool(eval_expr(req, env, {}, checked=False), "requires"):
            return False
    return True


def check_postconditions_concrete(fn_spec: FnSpec, args: list[Value], result: Value) -> bool:
    """Evaluates whether `(args, result)` satisfies all `ensures` clauses of `fn_spec`."""
    env: dict[str, Value] = {p.name: v for p, v in zip(fn_spec.params, args, strict=True)}
    env["result"] = result
    for ens in fn_spec.ensures:
        if not _expect_bool(eval_expr(ens, env, {}, checked=False), "ensures"):
            return False
    return True
