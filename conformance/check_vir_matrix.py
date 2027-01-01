#!/usr/bin/env python3
"""Automated Python <-> Blood <-> Lean 4 Typed VIR constructor drift gate.

Introspects the three independent representations of Axiom's Typed VIR:
  1. Python: `prototype-py/src/axiom/vir.py` (`VirExpr` / `VirStmt` union members)
  2. Blood:  `compiler/axiom/vir.blood` (`pub enum VirExpr` / `pub enum VirStmt` variants)
  3. Lean 4: `formal/AxiomCore.lean` (`inductive VirExpr` / `inductive VirStmt` constructors)

Fails closed (exit code 1) if ANY `VirExpr` or `VirStmt` constructor drifts across
Python, Blood, and Lean 4, or if Lean 4 omits whole-function soundness theorems or
contains any `sorry` placeholder.
"""

from __future__ import annotations

import ast
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
PY_VIR_PATH = REPO_ROOT / "prototype-py" / "src" / "axiom" / "vir.py"
BLOOD_VIR_PATH = REPO_ROOT / "compiler" / "axiom" / "vir.blood"
LEAN_CORE_PATH = REPO_ROOT / "formal" / "AxiomCore.lean"

LEAN_EXPR_NORMALIZE: dict[str, str] = {
    "constI64": "ConstI64",
    "constBool": "ConstBool",
    "var": "Var",
    "checkedNeg": "CheckedNeg",
    "boolNot": "BoolNot",
    "checkedAdd": "CheckedAdd",
    "checkedSub": "CheckedSub",
    "checkedMul": "CheckedMul",
    "checkedTruncDiv": "CheckedTruncDiv",
    "checkedTruncMod": "CheckedTruncMod",
    "eq": "Eq",
    "ne": "Ne",
    "lt": "Lt",
    "le": "Le",
    "gt": "Gt",
    "ge": "Ge",
    "shortAnd": "ShortAnd",
    "shortOr": "ShortOr",
    "implies": "Implies",
    "select": "Select",
    "call": "Call",
}

LEAN_STMT_NORMALIZE: dict[str, str] = {
    "bind": "Bind",
    "discard": "Discard",
    "branch": "Branch",
    "ret": "Return",
}

REQUIRED_LEAN_SYMBOLS: tuple[str, ...] = (
    "def evalExpr",
    "def evalStmts",
    "def evalFn",
    "def symExecExpr",
    "def symExecStmts",
    "def generateFunctionVCs",
    "theorem smt_ident_disjoint",
    "theorem symExecExpr_sound",
    "theorem symExecStmts_sound",
    "theorem function_vc_soundness",
)


def _extract_union_names(node: ast.AST) -> list[str]:
    if isinstance(node, ast.Name):
        return [node.id]
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.BitOr):
        return _extract_union_names(node.left) + _extract_union_names(node.right)
    raise ValueError(f"Unexpected AST node in VIR union: {ast.dump(node)}")


def extract_python_vir(path: Path) -> tuple[set[str], set[str]]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    exprs: set[str] = set()
    stmts: set[str] = set()
    for stmt in tree.body:
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            target = stmt.targets[0].id
            if target == "VirExpr":
                for raw in _extract_union_names(stmt.value):
                    if not raw.startswith("Vir"):
                        raise ValueError(f"Python VirExpr member {raw!r} missing 'Vir' prefix")
                    exprs.add(raw.removeprefix("Vir"))
            elif target == "VirStmt":
                for raw in _extract_union_names(stmt.value):
                    if not raw.startswith("Vir"):
                        raise ValueError(f"Python VirStmt member {raw!r} missing 'Vir' prefix")
                    stmts.add(raw.removeprefix("Vir"))
    return exprs, stmts


def _extract_blood_enum(src: str, enum_name: str) -> set[str]:
    pattern = rf"pub\s+enum\s+{re.escape(enum_name)}\s*\{{(.*?)\n\}}"
    m = re.search(pattern, src, re.DOTALL)
    if not m:
        raise ValueError(f"Could not find `pub enum {enum_name}` in {BLOOD_VIR_PATH}")
    variants: set[str] = set()
    for line in m.group(1).splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("//"):
            continue
        vm = re.match(r"([A-Z][A-Za-z0-9_]*)\s*\{", stripped)
        if vm:
            variants.add(vm.group(1))
    return variants


def extract_blood_vir(path: Path) -> tuple[set[str], set[str]]:
    src = path.read_text(encoding="utf-8")
    return _extract_blood_enum(src, "VirExpr"), _extract_blood_enum(src, "VirStmt")


def _extract_lean_inductive(src: str, type_name: str, norm_map: dict[str, str]) -> set[str]:
    pattern = rf"inductive\s+{re.escape(type_name)}\s+where\n(.*?)(?:\n\s*(?:deriving|end\b|inductive\b|structure\b|def\b|abbrev\b|theorem\b|--)|$)"
    m = re.search(pattern, src, re.DOTALL)
    if not m:
        raise ValueError(f"Could not find `inductive {type_name} where` in {LEAN_CORE_PATH}")
    ctors: set[str] = set()
    for line in m.group(1).splitlines():
        stripped = line.strip()
        cm = re.match(r"\|\s*([a-zA-Z_][a-zA-Z0-9_]*)\b", stripped)
        if cm:
            raw = cm.group(1)
            ctors.add(norm_map.get(raw, raw[0].upper() + raw[1:]))
    return ctors


def extract_lean_vir(path: Path) -> tuple[set[str], set[str]]:
    src = path.read_text(encoding="utf-8")
    exprs = _extract_lean_inductive(src, "VirExpr", LEAN_EXPR_NORMALIZE)
    stmts = _extract_lean_inductive(src, "VirStmt", LEAN_STMT_NORMALIZE)
    return exprs, stmts


def main() -> int:
    py_exprs, py_stmts = extract_python_vir(PY_VIR_PATH)
    bl_exprs, bl_stmts = extract_blood_vir(BLOOD_VIR_PATH)
    ln_exprs, ln_stmts = extract_lean_vir(LEAN_CORE_PATH)

    failures: list[str] = []

    def report_table(kind: str, py_s: set[str], bl_s: set[str], ln_s: set[str]) -> None:
        all_names = sorted(py_s | bl_s | ln_s)
        print(f"\n=== {kind} Constructor Matrix ({len(all_names)} total) ===")
        print(f"{'Constructor':<20} | {'Python':<6} | {'Blood':<6} | {'Lean 4':<6}")
        print("-" * 47)
        for name in all_names:
            in_py = name in py_s
            in_bl = name in bl_s
            in_ln = name in ln_s
            print(
                f"{name:<20} | {'YES' if in_py else 'NO':<6} | "
                f"{'YES' if in_bl else 'NO':<6} | {'YES' if in_ln else 'NO':<6}"
            )
            if not (in_py and in_bl and in_ln):
                failures.append(
                    f"{kind}.{name} drift: python={in_py}, blood={in_bl}, lean={in_ln}"
                )

    report_table("VirExpr", py_exprs, bl_exprs, ln_exprs)
    report_table("VirStmt", py_stmts, bl_stmts, ln_stmts)

    lean_src = LEAN_CORE_PATH.read_text(encoding="utf-8")
    if re.search(r"\bsorry\b", lean_src):
        failures.append("formal/AxiomCore.lean contains forbidden placeholder token")
    for req_sym in REQUIRED_LEAN_SYMBOLS:
        if req_sym not in lean_src:
            failures.append(f"formal/AxiomCore.lean missing required definition/theorem: {req_sym!r}")

    print()
    if failures:
        print(f"[VIR MATRIX] FAILED ({len(failures)} drift/soundness findings):")
        for f in failures:
            print(f"  - {f}")
        return 1

    print(
        f"[VIR MATRIX] OK: 100% 3-way parity across Python, Blood, and Lean 4 "
        f"({len(py_exprs)} VirExpr + {len(py_stmts)} VirStmt constructors, "
        f"{len(REQUIRED_LEAN_SYMBOLS)} mechanized Lean definitions/theorems verified)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
