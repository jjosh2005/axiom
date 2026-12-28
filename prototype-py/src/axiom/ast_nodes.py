"""AST definitions for Axiom .spec.ax and .impl.ax files."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List, Optional, Tuple


# --- Expressions ---

class Expr:
    pass


@dataclass(frozen=True)
class IntLit(Expr):
    value: int


@dataclass(frozen=True)
class BoolLit(Expr):
    value: bool


@dataclass(frozen=True)
class Var(Expr):
    name: str


@dataclass(frozen=True)
class UnaryOp(Expr):
    op: str  # "-", "!"
    operand: Expr


@dataclass(frozen=True)
class BinaryOp(Expr):
    op: str  # "+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">=", "&&", "||", "=>"
    left: Expr
    right: Expr


@dataclass(frozen=True)
class CallExpr(Expr):
    callee: str
    args: Tuple[Expr, ...]


@dataclass(frozen=True)
class IfExpr(Expr):
    cond: Expr
    then_expr: Expr
    else_expr: Expr


# --- Statements ---

class Stmt:
    pass


@dataclass(frozen=True)
class LetStmt(Stmt):
    name: str
    type_name: Optional[str]
    value: Expr


@dataclass(frozen=True)
class IfStmt(Stmt):
    cond: Expr
    then_body: Tuple[Stmt, ...]
    else_body: Tuple[Stmt, ...]


@dataclass(frozen=True)
class ReturnStmt(Stmt):
    value: Expr


# --- Parameters & Function Items ---

@dataclass(frozen=True)
class Param:
    name: str
    type_name: str
    mutable: bool = False


@dataclass(frozen=True)
class FnSpec:
    name: str
    params: Tuple[Param, ...]
    ret_type: str
    effects: Tuple[str, ...] = ()
    modifies: Tuple[str, ...] = ()
    requires: Tuple[Expr, ...] = ()
    ensures: Tuple[Expr, ...] = ()
    version: str = "1.0"


@dataclass(frozen=True)
class FnImpl:
    name: str
    params: Tuple[Param, ...]
    ret_type: str
    effects: Tuple[str, ...] = ()
    modifies: Tuple[str, ...] = ()
    requires: Tuple[Expr, ...] = ()
    ensures: Tuple[Expr, ...] = ()
    body: Tuple[Stmt, ...] = ()


@dataclass(frozen=True)
class SpecFile:
    functions: Tuple[FnSpec, ...]


@dataclass(frozen=True)
class ImplFile:
    functions: Tuple[FnImpl, ...]
