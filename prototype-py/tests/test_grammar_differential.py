"""Grammar-based differential VC testing with Hypothesis shrinking.

Generates arbitrary well-typed Axiom programs from the full core grammar:
  Expr := IntLit | BoolLit | Var | Unary(-, !) | Binary(+,-,*,/,%,==,!=,<,<=,>,>=,&&,||,=>)
        | IfExpr | CallExpr
  Stmt := LetStmt (with variable shadowing) | IfStmt | ReturnStmt

Round-trips every generated program through source text -> parser -> VIR -> VC generator,
and differentially verifies:
  1. Soundness: if Z3 returns Verified, concrete execution in `semantics.py` never traps
     and always satisfies `ensures` across boundary + sampled inputs.
  2. Refutation fidelity: if Z3 returns Refuted, the Z3 counterexample satisfies `requires`
     and genuinely traps, violates a callee precondition, or violates `ensures` in concrete
     execution (because the helper spec is exact).
  3. Dual-solver agreement: Z3 and cvc5 never disagree (Verified vs. Refuted) on any
     generated obligation.
"""

from __future__ import annotations

import itertools
import sys
import unittest
from pathlib import Path
from typing import cast

import cvc5
from hypothesis import given, settings
from hypothesis import strategies as st

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from axiom.ast_nodes import (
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
from axiom.parser import I64_MAX, I64_MIN, parse_impl, parse_spec
from axiom.semantics import (
    RuntimeTrap,
    Value,
    check_postconditions_concrete,
    check_preconditions_concrete,
    eval_expr,
)
from axiom.vcgen import VerifyStatus, verify_function
from axiom.vir import check_spec_file, lower_to_vir
from axiom.vir_interp import (
    VirPreconditionTrap,
    VirRuntimeTrap,
    check_vir_postconditions,
    check_vir_preconditions,
    eval_vir_function,
)


def _solve_smt2_cvc5(smt2: str, timeout_ms: int = 2000) -> str:
    tm = cvc5.TermManager()
    solver = cvc5.Solver(tm)
    solver.setOption("tlimit-per", str(timeout_ms))
    if "(set-logic " not in smt2:
        solver.setLogic("ALL")
    parser = cvc5.InputParser(solver)
    sm = parser.getSymbolManager()
    parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, smt2, "grammar_vc.smt2")
    last_status = "unknown"
    while True:
        cmd = parser.nextCommand()
        if cmd.isNull():
            break
        out = cmd.invoke(solver, sm)
        if out:
            tok = out.strip().splitlines()[-1].strip()
            if tok in ("unsat", "sat", "unknown"):
                last_status = tok
    return last_status

HELPER_SPEC_SRC = """
spec fn helper(h: i64) -> i64
    requires { h >= -1000 && h <= 1000 }
    ensures { result == h + 1 }
"""

HELPER_IMPL_SRC = """
fn helper(h: i64) -> i64 {
    return h + 1;
}
"""


class CalleePrecondTrap(Exception):
    """Raised when concrete execution invokes a callee violating its `requires`."""


def _eval_expr_checked_calls(
    expr: Expr,
    env: dict[str, Value],
    impls: dict[str, FnImpl],
    specs: dict[str, FnSpec],
) -> Value:
    """Reference evaluator that also enforces callee `requires` at call boundaries."""
    if isinstance(expr, (IntLit, BoolLit, Var)):
        return eval_expr(expr, env, impls, checked=True)
    if isinstance(expr, UnaryOp):
        v = _eval_expr_checked_calls(expr.operand, env, impls, specs)
        return eval_expr(UnaryOp(expr.op, _lit_node(v)), {}, impls, checked=True)
    if isinstance(expr, BinaryOp):
        if expr.op == "&&":
            lhs = _eval_expr_checked_calls(expr.left, env, impls, specs)
            if not lhs:
                return False
            return _eval_expr_checked_calls(expr.right, env, impls, specs)
        if expr.op == "||":
            lhs = _eval_expr_checked_calls(expr.left, env, impls, specs)
            if lhs:
                return True
            return _eval_expr_checked_calls(expr.right, env, impls, specs)
        if expr.op == "=>":
            lhs = _eval_expr_checked_calls(expr.left, env, impls, specs)
            if not lhs:
                return True
            return _eval_expr_checked_calls(expr.right, env, impls, specs)
        lv = _eval_expr_checked_calls(expr.left, env, impls, specs)
        rv = _eval_expr_checked_calls(expr.right, env, impls, specs)
        return eval_expr(BinaryOp(expr.op, _lit_node(lv), _lit_node(rv)), {}, impls, checked=True)
    if isinstance(expr, IfExpr):
        cond = _eval_expr_checked_calls(expr.cond, env, impls, specs)
        branch = expr.then_expr if cond else expr.else_expr
        return _eval_expr_checked_calls(branch, env, impls, specs)
    if isinstance(expr, CallExpr):
        arg_vals = [_eval_expr_checked_calls(a, env, impls, specs) for a in expr.args]
        if expr.callee in specs and not check_preconditions_concrete(specs[expr.callee], arg_vals):
            raise CalleePrecondTrap(f"Callee {expr.callee!r} precondition violated for {arg_vals}")
        return _eval_fn_checked_calls(impls[expr.callee], arg_vals, impls, specs)
    raise ValueError(f"Unsupported expr: {type(expr).__name__}")


def _lit_node(val: Value) -> Expr:
    if isinstance(val, bool):
        return BoolLit(val)
    return IntLit(val)


def _eval_stmts_checked_calls(
    stmts: tuple[Stmt, ...],
    env: dict[str, Value],
    impls: dict[str, FnImpl],
    specs: dict[str, FnSpec],
) -> tuple[bool, Value | None]:
    local_env = dict(env)
    for stmt in stmts:
        if isinstance(stmt, LetStmt):
            v = _eval_expr_checked_calls(stmt.value, local_env, impls, specs)
            if stmt.name != "_discard":
                local_env[stmt.name] = v
        elif isinstance(stmt, ReturnStmt):
            return True, _eval_expr_checked_calls(stmt.value, local_env, impls, specs)
        elif isinstance(stmt, IfStmt):
            cond = _eval_expr_checked_calls(stmt.cond, local_env, impls, specs)
            branch = stmt.then_body if cond else stmt.else_body
            returned, ret_val = _eval_stmts_checked_calls(branch, local_env, impls, specs)
            if returned:
                return True, ret_val
    return False, None


def _eval_fn_checked_calls(
    fn_impl: FnImpl,
    args: list[Value],
    impls: dict[str, FnImpl],
    specs: dict[str, FnSpec],
) -> Value:
    env: dict[str, Value] = {p.name: v for p, v in zip(fn_impl.params, args, strict=True)}
    returned, ret_val = _eval_stmts_checked_calls(fn_impl.body, env, impls, specs)
    if not returned or ret_val is None:
        raise RuntimeError(f"Function {fn_impl.name} exited without returning")
    return ret_val


def _fmt_expr(e: Expr) -> str:
    if isinstance(e, IntLit):
        if e.value == I64_MIN:
            return "i64::MIN"
        if e.value == I64_MAX:
            return "i64::MAX"
        return str(e.value)
    if isinstance(e, BoolLit):
        return "true" if e.value else "false"
    if isinstance(e, Var):
        return e.name
    if isinstance(e, UnaryOp):
        return f"({e.op}{_fmt_expr(e.operand)})"
    if isinstance(e, BinaryOp):
        return f"({_fmt_expr(e.left)} {e.op} {_fmt_expr(e.right)})"
    if isinstance(e, IfExpr):
        return f"(if {_fmt_expr(e.cond)} {{ {_fmt_expr(e.then_expr)} }} else {{ {_fmt_expr(e.else_expr)} }})"
    if isinstance(e, CallExpr):
        args_s = ", ".join(_fmt_expr(a) for a in e.args)
        return f"{e.callee}({args_s})"
    raise ValueError(f"Cannot format {type(e).__name__}")


def _fmt_stmts(stmts: list[Stmt], indent: str = "    ") -> str:
    lines: list[str] = []
    for s in stmts:
        if isinstance(s, LetStmt):
            lines.append(f"{indent}let {s.name} = {_fmt_expr(s.value)};")
        elif isinstance(s, ReturnStmt):
            lines.append(f"{indent}return {_fmt_expr(s.value)};")
        elif isinstance(s, IfStmt):
            lines.append(f"{indent}if {_fmt_expr(s.cond)} {{")
            lines.append(_fmt_stmts(list(s.then_body), indent + "    "))
            lines.append(f"{indent}}} else {{")
            lines.append(_fmt_stmts(list(s.else_body), indent + "    "))
            lines.append(f"{indent}}}")
    return "\n".join(lines)


def _gen_expr(
    draw: st.DrawFn,
    ty: str,
    env: dict[str, str],
    depth: int,
) -> Expr:
    vars_of_ty = [k for k, v in env.items() if v == ty]
    if depth <= 0:
        if ty == "i64":
            if len(vars_of_ty) > 0 and draw(st.booleans()):
                return Var(draw(st.sampled_from(vars_of_ty)))
            val = draw(st.sampled_from([I64_MIN, -7, -2, -1, 0, 1, 2, 7, 10, I64_MAX]))
            return IntLit(val)
        if len(vars_of_ty) > 0 and draw(st.booleans()):
            return Var(draw(st.sampled_from(vars_of_ty)))
        return BoolLit(draw(st.booleans()))

    if ty == "i64":
        kind = draw(st.sampled_from(["atom", "unary", "bin", "if", "call"]))
        if kind == "atom":
            return _gen_expr(draw, "i64", env, 0)
        if kind == "unary":
            return UnaryOp("-", _gen_expr(draw, "i64", env, depth - 1))
        if kind == "bin":
            op = draw(st.sampled_from(["+", "-", "*", "/", "%"]))
            return BinaryOp(
                op,
                _gen_expr(draw, "i64", env, depth - 1),
                _gen_expr(draw, "i64", env, depth - 1),
            )
        if kind == "if":
            return IfExpr(
                _gen_expr(draw, "bool", env, depth - 1),
                _gen_expr(draw, "i64", env, depth - 1),
                _gen_expr(draw, "i64", env, depth - 1),
            )
        return CallExpr("helper", (_gen_expr(draw, "i64", env, depth - 1),))

    # ty == "bool"
    kind = draw(st.sampled_from(["atom", "not", "cmp", "logic", "if"]))
    if kind == "atom":
        return _gen_expr(draw, "bool", env, 0)
    if kind == "not":
        return UnaryOp("!", _gen_expr(draw, "bool", env, depth - 1))
    if kind == "cmp":
        op = draw(st.sampled_from(["==", "!=", "<", "<=", ">", ">="]))
        return BinaryOp(
            op,
            _gen_expr(draw, "i64", env, depth - 1),
            _gen_expr(draw, "i64", env, depth - 1),
        )
    if kind == "logic":
        op = draw(st.sampled_from(["&&", "||", "=>"]))
        return BinaryOp(
            op,
            _gen_expr(draw, "bool", env, depth - 1),
            _gen_expr(draw, "bool", env, depth - 1),
        )
    return IfExpr(
        _gen_expr(draw, "bool", env, depth - 1),
        _gen_expr(draw, "bool", env, depth - 1),
        _gen_expr(draw, "bool", env, depth - 1),
    )


def _gen_block(
    draw: st.DrawFn,
    ret_ty: str,
    env: dict[str, str],
    stmt_depth: int,
    expr_depth: int,
) -> list[Stmt]:
    local_env = dict(env)
    stmts: list[Stmt] = []
    n_lets = draw(st.integers(min_value=0, max_value=2))
    for i in range(n_lets):
        let_ty = draw(st.sampled_from(["i64", "bool"]))
        # Deliberately test both fresh locals and parameter shadowing
        candidates = [f"t{stmt_depth}_{i}"] + [k for k, v in local_env.items() if v == let_ty]
        name = draw(st.sampled_from(candidates))
        val = _gen_expr(draw, let_ty, local_env, expr_depth)
        stmts.append(LetStmt(name, None, val))
        local_env[name] = let_ty

    if stmt_depth > 0 and draw(st.booleans()):
        cond = _gen_expr(draw, "bool", local_env, expr_depth)
        then_b = _gen_block(draw, ret_ty, local_env, stmt_depth - 1, max(1, expr_depth - 1))
        else_b = _gen_block(draw, ret_ty, local_env, stmt_depth - 1, max(1, expr_depth - 1))
        stmts.append(IfStmt(cond, tuple(then_b), tuple(else_b)))
    else:
        stmts.append(ReturnStmt(_gen_expr(draw, ret_ty, local_env, expr_depth)))
    return stmts


@st.composite
def generated_axiom_program(draw: st.DrawFn) -> tuple[str, str]:
    """Generates a well-typed `(spec_src, impl_src)` pair from the Axiom core grammar."""
    ret_ty = draw(st.sampled_from(["i64", "bool"]))
    pre_clause = draw(
        st.sampled_from(
            [
                "a >= -10 && a <= 10 && b >= -10 && b <= 10",
                "a >= -10 && a <= 10 && b >= 1 && b <= 10",
                "a > i64::MIN && b != 0 && !(a == i64::MIN && b == -1)",
                "a >= 0 && a <= 100 && b >= 1 && b <= 5",
                "true",
            ]
        )
    )
    if ret_ty == "i64":
        post_clause = draw(
            st.sampled_from(
                [
                    "result >= i64::MIN",
                    "result >= 0",
                    "result >= -1000 && result <= 1000",
                    "result == a + b",
                    "result != 0",
                ]
            )
        )
    else:
        post_clause = draw(
            st.sampled_from(
                [
                    "true",
                    "result == f",
                    "result == true || result == false",
                    "result => (a >= b || !f)",
                ]
            )
        )

    base_env = {"a": "i64", "b": "i64", "f": "bool"}
    body = _gen_block(draw, ret_ty, base_env, stmt_depth=1, expr_depth=2)

    spec_src = (
        f"{HELPER_SPEC_SRC}\n"
        f"spec fn gen_fn(a: i64, b: i64, f: bool) -> {ret_ty}\n"
        f"    requires {{ {pre_clause} }}\n"
        f"    ensures {{ {post_clause} }}\n"
    )
    impl_src = (
        f"{HELPER_IMPL_SRC}\n"
        f"fn gen_fn(a: i64, b: i64, f: bool) -> {ret_ty} {{\n"
        f"{_fmt_stmts(body)}\n"
        f"}}\n"
    )
    return spec_src, impl_src


SAMPLE_I64S = [I64_MIN, I64_MIN + 1, -10, -7, -1, 0, 1, 2, 7, 10, I64_MAX - 1, I64_MAX]


class TestGrammarDifferentialSoundness(unittest.TestCase):
    @settings(max_examples=45, deadline=None)
    @given(prog=generated_axiom_program())
    def test_01_grammar_verified_and_refuted_match_reference_semantics(
        self, prog: tuple[str, str]
    ) -> None:
        spec_src, impl_src = prog
        sf = parse_spec(spec_src)
        im = parse_impl(impl_src)
        specs = check_spec_file(sf)
        impl_map = {f.name: f for f in im.functions}
        vir_fns = lower_to_vir(sf, im)
        vir_map = {f.name: f for f in vir_fns}
        target_ir = vir_map["gen_fn"]

        vr = verify_function(target_ir, specs, timeout_ms=2500)
        if vr.status == VerifyStatus.UNKNOWN:
            return  # Unknown is sound (never claims Verified)

        if vr.status == VerifyStatus.VERIFIED:
            # Test across boundary & interior values: MUST never trap and MUST satisfy ensures
            # in BOTH the AST reference interpreter AND the independent Typed VIR interpreter!
            for a, b, f in itertools.product([-10, -1, 0, 1, 2, 10, I64_MIN, I64_MAX], [-1, 0, 1, 2, 5], [False, True]):
                args: list[Value] = [a, b, f]
                if not check_preconditions_concrete(specs["gen_fn"], args):
                    continue
                self.assertTrue(check_vir_preconditions(target_ir, args))
                ret = _eval_fn_checked_calls(impl_map["gen_fn"], args, impl_map, specs)
                vir_ret = eval_vir_function(target_ir, args, vir_map, enforce_callee_preconds=True)
                self.assertEqual(
                    ret,
                    vir_ret,
                    f"AST vs VIR interpreter mismatch on {args}: ast={ret}, vir={vir_ret}\n{impl_src}",
                )
                self.assertTrue(
                    check_postconditions_concrete(specs["gen_fn"], args, ret)
                    and check_vir_postconditions(target_ir, args, vir_ret),
                    f"SOUNDNESS BUG! Verified program violated postcondition on {args} -> {ret}\n"
                    f"SPEC:\n{spec_src}\nIMPL:\n{impl_src}",
                )
            return

        # vr.status == VerifyStatus.REFUTED
        refuted = [ob for ob in vr.obligations if ob.status == VerifyStatus.REFUTED]
        self.assertGreater(len(refuted), 0)
        ce = refuted[0].counterexample
        if ce is None:
            return
        args_ce: list[Value] = []
        for p in specs["gen_fn"].params:
            if p.name not in ce:
                args_ce.append(0 if p.type_name == "i64" else False)
            else:
                val = ce[p.name]
                if p.type_name == "i64":
                    args_ce.append(cast(int, val))
                else:
                    args_ce.append(cast(bool, val))

        self.assertTrue(
            check_preconditions_concrete(specs["gen_fn"], args_ce),
            f"Z3 counterexample {ce} failed requires!\nSPEC:\n{spec_src}\nIMPL:\n{impl_src}",
        )
        trapped = False
        post_ok = True
        try:
            ret = _eval_fn_checked_calls(impl_map["gen_fn"], args_ce, impl_map, specs)
            post_ok = check_postconditions_concrete(specs["gen_fn"], args_ce, ret)
        except (RuntimeTrap, CalleePrecondTrap):
            trapped = True
        vir_trapped = False
        vir_post_ok = True
        try:
            vir_ret = eval_vir_function(target_ir, args_ce, vir_map, enforce_callee_preconds=True)
            vir_post_ok = check_vir_postconditions(target_ir, args_ce, vir_ret)
        except (VirRuntimeTrap, VirPreconditionTrap):
            vir_trapped = True
        self.assertEqual(trapped, vir_trapped)
        self.assertEqual(post_ok, vir_post_ok)
        self.assertTrue(
            trapped or not post_ok,
            f"SPURIOUS REFUTATION! Z3 counterexample {ce} ({refuted[0].label}) succeeded cleanly!\n"
            f"SPEC:\n{spec_src}\nIMPL:\n{impl_src}",
        )

    @settings(max_examples=20, deadline=None)
    @given(prog=generated_axiom_program())
    def test_02_grammar_dual_solver_z3_vs_cvc5_never_disagree(
        self, prog: tuple[str, str]
    ) -> None:
        spec_src, impl_src = prog
        sf = parse_spec(spec_src)
        im = parse_impl(impl_src)
        specs = check_spec_file(sf)
        vir_fns = lower_to_vir(sf, im)
        target_ir = next(f for f in vir_fns if f.name == "gen_fn")

        vr = verify_function(target_ir, specs, timeout_ms=2000)
        for ob in vr.obligations:
            if not ob.smt2 or ob.status == VerifyStatus.UNKNOWN:
                continue
            cvc_status = _solve_smt2_cvc5(ob.smt2, timeout_ms=2000)
            if cvc_status == "unknown":
                continue
            expected = "unsat" if ob.status == VerifyStatus.VERIFIED else "sat"
            self.assertEqual(
                cvc_status,
                expected,
                f"SOLVER DISAGREEMENT on {ob.label}: Z3={ob.status.value}, cvc5={cvc_status}\n"
                f"SPEC:\n{spec_src}\nIMPL:\n{impl_src}\nSMT2:\n{ob.smt2}",
            )


if __name__ == "__main__":
    unittest.main(verbosity=2)
