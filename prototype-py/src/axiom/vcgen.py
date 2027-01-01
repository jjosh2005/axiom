"""Verification Condition (VC) generator and Z3 SMT solver engine.

Operates on Independent Typed VIR (`VirExpr` / `VirStmt` with unique integer
`SymbolId`s) and guarantees structurally disjoint SMT namespaces:
  - Source VIR symbols (`VirSymbol.id`)  -> `ax_sym_<id>`
  - Generated fresh call results         -> `ax_call_<counter>`
  - SIS standalone spec variables        -> `ax_p_<name>`

Raw user identifier strings are NEVER used as Z3 symbol identities, eliminating
the class of symbolic variable collision bugs by construction.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass, field
from enum import StrEnum

import z3

from .ast_nodes import (
    BinaryOp,
    BoolLit,
    CallExpr,
    Expr,
    FnSpec,
    IfExpr,
    IntLit,
    UnaryOp,
    Var,
)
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
    VirSpec,
    VirStmt,
    VirVar,
    lower_spec_to_vir,
    validate_vir_fn,
)


class VerifyStatus(StrEnum):
    VERIFIED = "Verified"
    REFUTED = "Refuted"
    UNKNOWN = "Unknown"


@dataclass
class ObligationResult:
    label: str
    status: VerifyStatus
    counterexample: dict[str, object] | None = None
    reason: str | None = None
    smt2: str = ""


@dataclass
class FunctionVerifyResult:
    name: str
    status: VerifyStatus
    obligations: list[ObligationResult] = field(default_factory=list)
    vc_hash: str = ""
    solver_version: str = ""


def z3_version_string() -> str:
    return f"z3-{z3.get_version_string()}"


def _make_smt_const(smt_name: str, type_name: str) -> z3.ExprRef:
    if type_name == "i64":
        return z3.Int(smt_name)
    if type_name == "bool":
        return z3.Bool(smt_name)
    raise ValueError(f"Unsupported Z3 type: {type_name}")


def _make_sym_var(sym_id: int, type_name: str) -> z3.ExprRef:
    """Creates a Z3 constant in the disjoint `ax_sym_<id>` namespace for a VIR symbol."""
    return _make_smt_const(f"ax_sym_{sym_id}", type_name)


def _make_var(name: str, type_name: str) -> z3.ExprRef:
    """Creates a namespaced Z3 constant (`ax_p_<name>`) for standalone SIS spec checks."""
    return _make_smt_const(f"ax_p_{name}", type_name)


def i64_bounds(var: z3.ArithRef) -> z3.BoolRef:
    return z3.And(var >= I64_MIN, var <= I64_MAX)


def _extract_model(model: z3.ModelRef, sym_vars: dict[str, z3.ExprRef]) -> dict[str, object]:
    out: dict[str, object] = {}
    for name, sym in sym_vars.items():
        val = model.eval(sym, model_completion=True)
        if z3.is_int_value(val):
            out[name] = val.as_long()
        elif z3.is_true(val):
            out[name] = True
        elif z3.is_false(val):
            out[name] = False
        else:
            out[name] = str(val)
    return out


class _SymExecState:
    def __init__(self, vir_specs: dict[str, VirSpec]) -> None:
        self.vir_specs = vir_specs
        self._call_counter = 0

    def fresh_call_var(self, ret_type: str) -> z3.ExprRef:
        """Allocates a fresh call-result constant in the disjoint `ax_call_<n>` namespace."""
        self._call_counter += 1
        return _make_smt_const(f"ax_call_{self._call_counter}", ret_type)


def trunc_div(a: z3.ArithRef, b: z3.ArithRef) -> z3.ArithRef:
    """Truncating-toward-zero integer division matching hardware IDIV / Blood `/`."""
    return z3.If(
        a >= 0,
        z3.If(b >= 0, a / b, -(a / (-b))),
        z3.If(b >= 0, -((-a) / b), (-a) / (-b)),
    )


def trunc_mod(a: z3.ArithRef, b: z3.ArithRef) -> z3.ArithRef:
    """Truncating-toward-zero integer remainder matching hardware IDIV / Blood `%`."""
    return a - trunc_div(a, b) * b


@dataclass(frozen=True)
class _SafetyObligation:
    label: str
    goal: z3.BoolRef
    assumptions_before: tuple[z3.BoolRef, ...] = ()
    path_conds_before: tuple[z3.BoolRef, ...] = ()


# --- Standalone AST expression translation (for SIS consistency & refinement on specs) ---


def expr_to_z3(
    expr: Expr,
    env: dict[str, z3.ExprRef],
) -> z3.ExprRef:
    """Translates a mathematical spec AST Expr (no calls/overflow traps) into Z3."""
    if isinstance(expr, IntLit):
        return z3.IntVal(expr.value)
    if isinstance(expr, BoolLit):
        return z3.BoolVal(expr.value)
    if isinstance(expr, Var):
        return env[expr.name]
    if isinstance(expr, UnaryOp):
        v = expr_to_z3(expr.operand, env)
        if expr.op == "-":
            return -v
        if expr.op == "!":
            return z3.Not(v)
        raise ValueError(f"Unknown unary op: {expr.op}")
    if isinstance(expr, BinaryOp):
        lhs = expr_to_z3(expr.left, env)
        rhs = expr_to_z3(expr.right, env)
        op = expr.op
        if op == "+":
            return lhs + rhs
        if op == "-":
            return lhs - rhs
        if op == "*":
            return lhs * rhs
        if op == "/":
            return trunc_div(lhs, rhs)
        if op == "%":
            return trunc_mod(lhs, rhs)
        if op == "==":
            return lhs == rhs
        if op == "!=":
            return lhs != rhs
        if op == "<":
            return lhs < rhs
        if op == "<=":
            return lhs <= rhs
        if op == ">":
            return lhs > rhs
        if op == ">=":
            return lhs >= rhs
        if op == "&&":
            return z3.And(lhs, rhs)
        if op == "||":
            return z3.Or(lhs, rhs)
        if op == "=>":
            return z3.Implies(lhs, rhs)
        raise ValueError(f"Unknown binary op: {op}")
    if isinstance(expr, IfExpr):
        return z3.If(
            expr_to_z3(expr.cond, env),
            expr_to_z3(expr.then_expr, env),
            expr_to_z3(expr.else_expr, env),
        )
    if isinstance(expr, CallExpr):
        raise ValueError(f"Function call {expr.callee!r} is not permitted in spec expressions")
    raise ValueError(f"Unsupported expression: {type(expr).__name__}")


# --- Typed VIR -> Z3 Translation (SymbolId-keyed, Disjoint Namespaces) ---


def vir_expr_to_z3(
    expr: VirExpr,
    env: dict[int, z3.ExprRef],
    *,
    check_overflow: bool = False,
    safety_vcs: list[_SafetyObligation] | None = None,
    assumptions: list[z3.BoolRef] | None = None,
    exec_state: _SymExecState | None = None,
) -> z3.ExprRef:
    """Translates a Typed VIR expression into Z3, indexing variables solely by SymbolId."""
    if isinstance(expr, VirConstI64):
        return z3.IntVal(expr.value)
    if isinstance(expr, VirConstBool):
        return z3.BoolVal(expr.value)
    if isinstance(expr, VirVar):
        return env[expr.sym_id]
    if isinstance(expr, VirCheckedNeg):
        v = vir_expr_to_z3(
            expr.operand,
            env,
            check_overflow=check_overflow,
            safety_vcs=safety_vcs,
            assumptions=assumptions,
            exec_state=exec_state,
        )
        res = -v
        if check_overflow and safety_vcs is not None:
            snap = tuple(assumptions) if assumptions else ()
            safety_vcs.append(_SafetyObligation("negation_overflow", i64_bounds(res), snap))
        return res
    if isinstance(expr, VirBoolNot):
        return z3.Not(
            vir_expr_to_z3(
                expr.operand,
                env,
                check_overflow=check_overflow,
                safety_vcs=safety_vcs,
                assumptions=assumptions,
                exec_state=exec_state,
            )
        )
    if isinstance(expr, (VirShortAnd, VirShortOr, VirImplies)):
        lhs = vir_expr_to_z3(
            expr.left,
            env,
            check_overflow=check_overflow,
            safety_vcs=safety_vcs,
            assumptions=assumptions,
            exec_state=exec_state,
        )
        guard = z3.Not(lhs) if isinstance(expr, VirShortOr) else lhs
        r_vcs: list[_SafetyObligation] = []
        r_assums = list(assumptions) if assumptions is not None else None
        pre_len = len(r_assums) if r_assums is not None else 0
        rhs = vir_expr_to_z3(
            expr.right,
            env,
            check_overflow=check_overflow,
            safety_vcs=r_vcs,
            assumptions=r_assums,
            exec_state=exec_state,
        )
        if assumptions is not None and r_assums is not None:
            for a in r_assums[pre_len:]:
                assumptions.append(z3.Implies(guard, a))
        if safety_vcs is not None:
            for sv in r_vcs:
                safety_vcs.append(
                    _SafetyObligation(sv.label, z3.Implies(guard, sv.goal), sv.assumptions_before)
                )
        if isinstance(expr, VirShortAnd):
            return z3.And(lhs, rhs)
        if isinstance(expr, VirShortOr):
            return z3.Or(lhs, rhs)
        return z3.Implies(lhs, rhs)
    if isinstance(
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
        ),
    ):
        lhs = vir_expr_to_z3(
            expr.left,
            env,
            check_overflow=check_overflow,
            safety_vcs=safety_vcs,
            assumptions=assumptions,
            exec_state=exec_state,
        )
        rhs = vir_expr_to_z3(
            expr.right,
            env,
            check_overflow=check_overflow,
            safety_vcs=safety_vcs,
            assumptions=assumptions,
            exec_state=exec_state,
        )
        snap = tuple(assumptions) if assumptions else ()
        if isinstance(expr, VirCheckedAdd):
            res = lhs + rhs
            if check_overflow and safety_vcs is not None:
                safety_vcs.append(_SafetyObligation("add_overflow", i64_bounds(res), snap))
            return res
        if isinstance(expr, VirCheckedSub):
            res = lhs - rhs
            if check_overflow and safety_vcs is not None:
                safety_vcs.append(_SafetyObligation("sub_overflow", i64_bounds(res), snap))
            return res
        if isinstance(expr, VirCheckedMul):
            res = lhs * rhs
            if check_overflow and safety_vcs is not None:
                safety_vcs.append(_SafetyObligation("mul_overflow", i64_bounds(res), snap))
            return res
        if isinstance(expr, VirCheckedTruncDiv):
            if check_overflow and safety_vcs is not None:
                safety_vcs.append(_SafetyObligation("div_by_zero", rhs != 0, snap))
                safety_vcs.append(
                    _SafetyObligation("div_overflow", z3.Not(z3.And(lhs == I64_MIN, rhs == -1)), snap)
                )
            return trunc_div(lhs, rhs)
        if isinstance(expr, VirCheckedTruncMod):
            if check_overflow and safety_vcs is not None:
                safety_vcs.append(_SafetyObligation("mod_by_zero", rhs != 0, snap))
                safety_vcs.append(
                    _SafetyObligation("mod_overflow", z3.Not(z3.And(lhs == I64_MIN, rhs == -1)), snap)
                )
            return trunc_mod(lhs, rhs)
        if isinstance(expr, VirEq):
            return lhs == rhs
        if isinstance(expr, VirNe):
            return lhs != rhs
        if isinstance(expr, VirLt):
            return lhs < rhs
        if isinstance(expr, VirLe):
            return lhs <= rhs
        if isinstance(expr, VirGt):
            return lhs > rhs
        return lhs >= rhs
    if isinstance(expr, VirSelect):
        c = vir_expr_to_z3(
            expr.cond,
            env,
            check_overflow=check_overflow,
            safety_vcs=safety_vcs,
            assumptions=assumptions,
            exec_state=exec_state,
        )
        t_vcs: list[_SafetyObligation] = []
        e_vcs: list[_SafetyObligation] = []
        t_assums = list(assumptions) if assumptions is not None else None
        e_assums = list(assumptions) if assumptions is not None else None
        base_len = len(assumptions) if assumptions is not None else 0
        t = vir_expr_to_z3(
            expr.then_expr,
            env,
            check_overflow=check_overflow,
            safety_vcs=t_vcs,
            assumptions=t_assums,
            exec_state=exec_state,
        )
        e = vir_expr_to_z3(
            expr.else_expr,
            env,
            check_overflow=check_overflow,
            safety_vcs=e_vcs,
            assumptions=e_assums,
            exec_state=exec_state,
        )
        if assumptions is not None and t_assums is not None and e_assums is not None:
            for a in t_assums[base_len:]:
                assumptions.append(z3.Implies(c, a))
            for a in e_assums[base_len:]:
                assumptions.append(z3.Implies(z3.Not(c), a))
        if safety_vcs is not None:
            for sv in t_vcs:
                safety_vcs.append(_SafetyObligation(sv.label, z3.Implies(c, sv.goal), sv.assumptions_before))
            for sv in e_vcs:
                safety_vcs.append(_SafetyObligation(sv.label, z3.Implies(z3.Not(c), sv.goal), sv.assumptions_before))
        return z3.If(c, t, e)
    if isinstance(expr, VirCall):
        if exec_state is None or expr.callee not in exec_state.vir_specs:
            raise ValueError(f"Cannot symbolize call to unknown function {expr.callee!r}")
        callee_spec = exec_state.vir_specs[expr.callee]
        arg_vals = [
            vir_expr_to_z3(
                arg,
                env,
                check_overflow=check_overflow,
                safety_vcs=safety_vcs,
                assumptions=assumptions,
                exec_state=exec_state,
            )
            for arg in expr.args
        ]
        callee_env: dict[int, z3.ExprRef] = {
            p.id: v for p, v in zip(callee_spec.params, arg_vals, strict=True)
        }
        if safety_vcs is not None:
            snap = tuple(assumptions) if assumptions else ()
            for idx, req in enumerate(callee_spec.requires):
                safety_vcs.append(
                    _SafetyObligation(
                        f"call_{callee_spec.name}_pre_{idx}",
                        vir_expr_to_z3(req, callee_env),
                        snap,
                    )
                )
        res_var = exec_state.fresh_call_var(callee_spec.ret_type)
        callee_env[RESULT_SYM_ID] = res_var
        if assumptions is not None:
            if callee_spec.ret_type == "i64":
                assumptions.append(i64_bounds(res_var))
            for ens in callee_spec.ensures:
                assumptions.append(vir_expr_to_z3(ens, callee_env))
        return res_var

    raise ValueError(f"Unsupported VIR expression: {type(expr).__name__}")


@dataclass
class _ExecPath:
    path_conds: list[z3.BoolRef]
    assumptions: list[z3.BoolRef]
    safety_vcs: list[_SafetyObligation]
    return_val: z3.ExprRef | None


def _stamp_path_conds(
    vcs: list[_SafetyObligation], start_idx: int, path_conds: list[z3.BoolRef]
) -> list[_SafetyObligation]:
    snap = tuple(path_conds)
    out = list(vcs[:start_idx])
    for sv in vcs[start_idx:]:
        out.append(_SafetyObligation(sv.label, sv.goal, sv.assumptions_before, snap))
    return out


def _exec_vir_stmts(
    stmts: tuple[VirStmt, ...],
    env: dict[int, z3.ExprRef],
    path_conds: list[z3.BoolRef],
    assumptions: list[z3.BoolRef],
    safety_vcs: list[_SafetyObligation],
    exec_state: _SymExecState,
) -> list[_ExecPath]:
    if not stmts:
        return [_ExecPath(path_conds, assumptions, safety_vcs, None)]

    stmt = stmts[0]
    rest = stmts[1:]

    if isinstance(stmt, VirBind):
        start_len = len(safety_vcs)
        local_safety = list(safety_vcs)
        local_assumptions = list(assumptions)
        val = vir_expr_to_z3(
            stmt.value,
            env,
            check_overflow=True,
            safety_vcs=local_safety,
            assumptions=local_assumptions,
            exec_state=exec_state,
        )
        stamped = _stamp_path_conds(local_safety, start_len, path_conds)
        new_env = dict(env)
        new_env[stmt.sym_id] = val
        return _exec_vir_stmts(rest, new_env, path_conds, local_assumptions, stamped, exec_state)

    if isinstance(stmt, VirDiscard):
        start_len = len(safety_vcs)
        local_safety = list(safety_vcs)
        local_assumptions = list(assumptions)
        vir_expr_to_z3(
            stmt.value,
            env,
            check_overflow=True,
            safety_vcs=local_safety,
            assumptions=local_assumptions,
            exec_state=exec_state,
        )
        stamped = _stamp_path_conds(local_safety, start_len, path_conds)
        return _exec_vir_stmts(rest, env, path_conds, local_assumptions, stamped, exec_state)

    if isinstance(stmt, VirReturn):
        start_len = len(safety_vcs)
        local_safety = list(safety_vcs)
        local_assumptions = list(assumptions)
        val = vir_expr_to_z3(
            stmt.value,
            env,
            check_overflow=True,
            safety_vcs=local_safety,
            assumptions=local_assumptions,
            exec_state=exec_state,
        )
        stamped = _stamp_path_conds(local_safety, start_len, path_conds)
        return [_ExecPath(path_conds, local_assumptions, stamped, val)]

    if isinstance(stmt, VirBranch):
        start_len = len(safety_vcs)
        local_safety = list(safety_vcs)
        local_assumptions = list(assumptions)
        cond = vir_expr_to_z3(
            stmt.cond,
            env,
            check_overflow=True,
            safety_vcs=local_safety,
            assumptions=local_assumptions,
            exec_state=exec_state,
        )
        stamped = _stamp_path_conds(local_safety, start_len, path_conds)
        results: list[_ExecPath] = []
        then_paths = _exec_vir_stmts(
            stmt.then_body,
            dict(env),
            [*path_conds, cond],
            list(local_assumptions),
            list(stamped),
            exec_state,
        )
        for p in then_paths:
            if p.return_val is not None:
                results.append(p)
            else:
                results.extend(
                    _exec_vir_stmts(rest, dict(env), p.path_conds, p.assumptions, p.safety_vcs, exec_state)
                )
        else_paths = _exec_vir_stmts(
            stmt.else_body,
            dict(env),
            [*path_conds, z3.Not(cond)],
            list(local_assumptions),
            list(stamped),
            exec_state,
        )
        for p in else_paths:
            if p.return_val is not None:
                results.append(p)
            else:
                results.extend(
                    _exec_vir_stmts(rest, dict(env), p.path_conds, p.assumptions, p.safety_vcs, exec_state)
                )
        return results

    raise ValueError(f"Unsupported VIR statement: {type(stmt).__name__}")


def _collect_uninterpreted_consts(expr: z3.ExprRef, out: dict[str, str]) -> None:
    if expr.num_args() == 0:
        if expr.decl().kind() == z3.Z3_OP_UNINTERPRETED:
            out[expr.sexpr()] = str(expr.sort().sexpr())
        return
    for idx in range(expr.num_args()):
        _collect_uninterpreted_consts(expr.arg(idx), out)


def _z3_expr_to_flat_smt2(expr: z3.ExprRef) -> str:
    """Serializes a Z3 AST to flat, `let`-free SMT-LIB2 2.6 compatible with Carcara & cvc5."""
    if z3.is_int_value(expr):
        val = expr.as_long()
        return f"(- {-val})" if val < 0 else str(val)
    if z3.is_true(expr):
        return "true"
    if z3.is_false(expr):
        return "false"
    if expr.num_args() == 0:
        return str(expr.sexpr())
    op = expr.decl().name()
    if op == "if":
        op = "ite"
    args = " ".join(_z3_expr_to_flat_smt2(expr.arg(i)) for i in range(expr.num_args()))
    return f"({op} {args})"


def _z3_solver_to_flat_smt2(solver: z3.Solver) -> str:
    assertions = list(solver.assertions())
    decls: dict[str, str] = {}
    for a in assertions:
        _collect_uninterpreted_consts(a, decls)
    lines = ["(set-logic ALL)"]
    for name in sorted(decls):
        lines.append(f"(declare-const {name} {decls[name]})")
    for a in assertions:
        lines.append(f"(assert {_z3_expr_to_flat_smt2(a)})")
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def check_validity(
    assumptions: list[z3.BoolRef],
    goal: z3.BoolRef,
    sym_vars: dict[str, z3.ExprRef],
    label: str,
    *,
    timeout_ms: int = 5000,
    force_unknown: bool = False,
) -> ObligationResult:
    """Checks validity of (assumptions => goal) by testing sat(assumptions && !goal)."""
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    for a in assumptions:
        solver.add(a)
    solver.add(z3.Not(goal))
    smt2 = _z3_solver_to_flat_smt2(solver)

    if force_unknown:
        return ObligationResult(
            label=label,
            status=VerifyStatus.UNKNOWN,
            reason="Solver returned unknown (timeout or incomplete theory)",
            smt2=smt2,
        )

    res = solver.check()
    if res == z3.unsat:
        return ObligationResult(label=label, status=VerifyStatus.VERIFIED, smt2=smt2)
    if res == z3.sat:
        model = _extract_model(solver.model(), sym_vars)
        return ObligationResult(
            label=label,
            status=VerifyStatus.REFUTED,
            counterexample=model,
            reason=f"Counterexample violates {label}",
            smt2=smt2,
        )
    return ObligationResult(
        label=label,
        status=VerifyStatus.UNKNOWN,
        reason=f"Solver returned unknown: {solver.reason_unknown()}",
        smt2=smt2,
    )


def verify_function(
    fn_ir: VerifiedFnIR,
    all_specs: dict[str, FnSpec],
    *,
    timeout_ms: int = 5000,
    force_unknown: bool = False,
) -> FunctionVerifyResult:
    """Generates VCs directly from Typed VIR (`SymbolId`-keyed) and verifies them with Z3."""
    validate_vir_fn(fn_ir, all_specs)
    vir_specs: dict[str, VirSpec] = {name: lower_spec_to_vir(sp) for name, sp in all_specs.items()}

    # Disjoint SMT symbols (`ax_sym_<id>`) keyed by SymbolId; separate map for counterexample display.
    param_by_id: dict[int, z3.ExprRef] = {
        p.id: _make_sym_var(p.id, p.type_name) for p in fn_ir.params
    }
    display_vars: dict[str, z3.ExprRef] = {
        p.source_name: param_by_id[p.id] for p in fn_ir.params
    }

    base_assumptions: list[z3.BoolRef] = []
    for p in fn_ir.params:
        if p.type_name == "i64":
            base_assumptions.append(i64_bounds(param_by_id[p.id]))

    spec_pre_exprs = [vir_expr_to_z3(req, param_by_id) for req in fn_ir.requires]
    obligations: list[ObligationResult] = []

    # 1. Verify impl_requires is not stronger than spec_requires
    for idx, impl_req in enumerate(fn_ir.impl_requires):
        impl_pre_z3 = vir_expr_to_z3(impl_req, param_by_id)
        obligations.append(
            check_validity(
                base_assumptions + spec_pre_exprs,
                impl_pre_z3,
                display_vars,
                f"impl_precondition_not_stronger_{idx}",
                timeout_ms=timeout_ms,
                force_unknown=force_unknown,
            )
        )

    # 2. Symbolically execute Typed VIR body
    exec_state = _SymExecState(vir_specs)
    paths = _exec_vir_stmts(fn_ir.body, dict(param_by_id), [], [], [], exec_state)

    for p_idx, path in enumerate(paths):
        path_assumptions = base_assumptions + spec_pre_exprs + path.path_conds + path.assumptions

        # 2a. Safety VCs (overflow, div-by-zero, callee preconditions)
        for sv in path.safety_vcs:
            sv_assumptions = (
                base_assumptions
                + spec_pre_exprs
                + list(sv.path_conds_before)
                + list(sv.assumptions_before)
            )
            obligations.append(
                check_validity(
                    sv_assumptions,
                    sv.goal,
                    display_vars,
                    f"path{p_idx}_{sv.label}",
                    timeout_ms=timeout_ms,
                    force_unknown=force_unknown,
                )
            )

        # 2b. Postconditions (bind RESULT_SYM_ID -> path.return_val)
        if path.return_val is None:
            raise RuntimeError(f"Internal VC error: path {p_idx} of {fn_ir.name!r} has no return value")
        ens_env = dict(param_by_id)
        ens_env[RESULT_SYM_ID] = path.return_val
        for e_idx, ens in enumerate(fn_ir.ensures):
            ens_z3 = vir_expr_to_z3(ens, ens_env)
            obligations.append(
                check_validity(
                    path_assumptions,
                    ens_z3,
                    display_vars,
                    f"path{p_idx}_postcondition_{e_idx}",
                    timeout_ms=timeout_ms,
                    force_unknown=force_unknown,
                )
            )

    overall = VerifyStatus.VERIFIED
    for ob in obligations:
        if ob.status == VerifyStatus.REFUTED:
            overall = VerifyStatus.REFUTED
            break
        if ob.status == VerifyStatus.UNKNOWN:
            overall = VerifyStatus.UNKNOWN

    hasher = hashlib.sha256()
    for ob in obligations:
        hasher.update(ob.label.encode("utf-8"))
        hasher.update(b"\x00")
        hasher.update(ob.smt2.encode("utf-8"))
        hasher.update(b"\x00")

    return FunctionVerifyResult(
        name=fn_ir.name,
        status=overall,
        obligations=obligations,
        vc_hash=hasher.hexdigest(),
        solver_version=z3_version_string(),
    )
