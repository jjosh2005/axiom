"""Lexer and recursive-descent parser for Axiom .spec.ax and .impl.ax files."""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Optional, Tuple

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

I64_MIN = -(1 << 63)
I64_MAX = (1 << 63) - 1


class ParseError(Exception):
    pass


@dataclass(frozen=True)
class Token:
    kind: str
    value: str
    line: int
    col: int


KEYWORDS = {
    "spec",
    "fn",
    "let",
    "if",
    "else",
    "return",
    "true",
    "false",
    "needs",
    "modifies",
    "requires",
    "ensures",
    "mut",
    "version",
}

MULTI_CHAR_OPS = {
    "->": "ARROW",
    "=>": "FAT_ARROW",
    "==": "EQ",
    "!=": "NEQ",
    "<=": "LE",
    ">=": "GE",
    "&&": "AND",
    "||": "OR",
    "::": "DCOLON",
}

SINGLE_CHAR_TOKENS = {
    "(": "LPAREN",
    ")": "RPAREN",
    "{": "LBRACE",
    "}": "RBRACE",
    ",": "COMMA",
    ":": "COLON",
    ";": "SEMI",
    "+": "PLUS",
    "-": "MINUS",
    "*": "STAR",
    "/": "SLASH",
    "%": "PERCENT",
    "<": "LT",
    ">": "GT",
    "!": "BANG",
    "=": "ASSIGN",
}


def tokenize(source: str) -> List[Token]:
    tokens: List[Token] = []
    i = 0
    n = len(source)
    line = 1
    col = 1

    while i < n:
        ch = source[i]
        if ch in " \t\r":
            i += 1
            col += 1
            continue
        if ch == "\n":
            i += 1
            line += 1
            col = 1
            continue
        # Line comment
        if ch == "/" and i + 1 < n and source[i + 1] == "/":
            i += 2
            col += 2
            while i < n and source[i] != "\n":
                i += 1
                col += 1
            continue
        # Block comment
        if ch == "/" and i + 1 < n and source[i + 1] == "*":
            i += 2
            col += 2
            while i + 1 < n and not (source[i] == "*" and source[i + 1] == "/"):
                if source[i] == "\n":
                    line += 1
                    col = 1
                else:
                    col += 1
                i += 1
            if i + 1 >= n:
                raise ParseError(f"Unterminated block comment at line {line}")
            i += 2
            col += 2
            continue
        # String literal (used for version strings)
        if ch == '"':
            start_col = col
            i += 1
            col += 1
            buf = []
            while i < n and source[i] != '"':
                buf.append(source[i])
                i += 1
                col += 1
            if i >= n:
                raise ParseError(f"Unterminated string literal at line {line}:{start_col}")
            i += 1
            col += 1
            tokens.append(Token("STRING", "".join(buf), line, start_col))
            continue
        # Number
        if ch.isdigit():
            start_col = col
            start = i
            while i < n and (source[i].isdigit() or source[i] == "_"):
                i += 1
                col += 1
            raw = source[start:i].replace("_", "")
            tokens.append(Token("INT", raw, line, start_col))
            continue
        # Identifier / Keyword
        if ch.isalpha() or ch == "_":
            start_col = col
            start = i
            while i < n and (source[i].isalnum() or source[i] == "_"):
                i += 1
                col += 1
            word = source[start:i]
            kind = word.upper() if word in KEYWORDS else "IDENT"
            tokens.append(Token(kind, word, line, start_col))
            continue
        # Two-char operators
        if i + 1 < n and source[i : i + 2] in MULTI_CHAR_OPS:
            op = source[i : i + 2]
            tokens.append(Token(MULTI_CHAR_OPS[op], op, line, col))
            i += 2
            col += 2
            continue
        # Single-char tokens
        if ch in SINGLE_CHAR_TOKENS:
            tokens.append(Token(SINGLE_CHAR_TOKENS[ch], ch, line, col))
            i += 1
            col += 1
            continue

        raise ParseError(f"Unexpected character {ch!r} at {line}:{col}")

    tokens.append(Token("EOF", "", line, col))
    return tokens


MAX_PARSE_DEPTH = 64


class Parser:
    def __init__(self, tokens: List[Token]) -> None:
        self.tokens = tokens
        self.pos = 0
        self.depth = 0

    def peek(self, offset: int = 0) -> Token:
        idx = min(self.pos + offset, len(self.tokens) - 1)
        return self.tokens[idx]

    def advance(self) -> Token:
        tok = self.tokens[self.pos]
        self.pos += 1
        return tok

    def match(self, *kinds: str) -> Optional[Token]:
        if self.peek().kind in kinds:
            return self.advance()
        return None

    def expect(self, kind: str) -> Token:
        tok = self.peek()
        if tok.kind != kind:
            raise ParseError(
                f"Expected {kind}, got {tok.kind} ({tok.value!r}) at {tok.line}:{tok.col}"
            )
        return self.advance()

    # --- Top-level files ---

    def parse_spec_file(self) -> SpecFile:
        fns: List[FnSpec] = []
        while self.peek().kind != "EOF":
            fns.append(self.parse_fn_spec())
        return SpecFile(tuple(fns))

    def parse_impl_file(self) -> ImplFile:
        fns: List[FnImpl] = []
        while self.peek().kind != "EOF":
            fns.append(self.parse_fn_impl())
        return ImplFile(tuple(fns))

    def _parse_params(self) -> Tuple[Param, ...]:
        self.expect("LPAREN")
        params: List[Param] = []
        if self.peek().kind != "RPAREN":
            while True:
                is_mut = bool(self.match("MUT"))
                pname = self.expect("IDENT").value
                self.expect("COLON")
                ptype = self.expect("IDENT").value
                params.append(Param(pname, ptype, is_mut))
                if not self.match("COMMA"):
                    break
        self.expect("RPAREN")
        return tuple(params)

    def _parse_ident_block(self) -> Tuple[str, ...]:
        self.expect("LBRACE")
        items: List[str] = []
        while self.peek().kind != "RBRACE":
            items.append(self.expect("IDENT").value)
            self.match("COMMA")
        self.expect("RBRACE")
        return tuple(items)

    def _parse_clause_exprs(self) -> Tuple[Expr, ...]:
        self.expect("LBRACE")
        exprs: List[Expr] = []
        while self.peek().kind != "RBRACE":
            exprs.append(self.parse_expr())
            self.match("SEMI")
            self.match("COMMA")
        self.expect("RBRACE")
        return tuple(exprs)

    def _parse_clauses(
        self,
    ) -> Tuple[Tuple[str, ...], Tuple[str, ...], Tuple[Expr, ...], Tuple[Expr, ...], str]:
        effects: List[str] = []
        modifies: List[str] = []
        requires: List[Expr] = []
        ensures: List[Expr] = []
        version = "1.0"

        while self.peek().kind in ("NEEDS", "MODIFIES", "REQUIRES", "ENSURES", "VERSION"):
            tok = self.advance()
            if tok.kind == "NEEDS":
                effects.extend(self._parse_ident_block())
            elif tok.kind == "MODIFIES":
                modifies.extend(self._parse_ident_block())
            elif tok.kind == "REQUIRES":
                requires.extend(self._parse_clause_exprs())
            elif tok.kind == "ENSURES":
                ensures.extend(self._parse_clause_exprs())
            elif tok.kind == "VERSION":
                version = self.expect("STRING").value

        return (
            tuple(effects),
            tuple(modifies),
            tuple(requires),
            tuple(ensures),
            version,
        )

    def parse_fn_spec(self) -> FnSpec:
        self.match("SPEC")
        self.expect("FN")
        name = self.expect("IDENT").value
        params = self._parse_params()
        ret_type = "unit"
        if self.match("ARROW"):
            ret_type = self.expect("IDENT").value
        effects, modifies, requires, ensures, version = self._parse_clauses()
        self.match("SEMI")
        return FnSpec(
            name=name,
            params=params,
            ret_type=ret_type,
            effects=effects,
            modifies=modifies,
            requires=requires,
            ensures=ensures,
            version=version,
        )

    def parse_fn_impl(self) -> FnImpl:
        self.expect("FN")
        name = self.expect("IDENT").value
        params = self._parse_params()
        ret_type = "unit"
        if self.match("ARROW"):
            ret_type = self.expect("IDENT").value
        effects, modifies, requires, ensures, _ = self._parse_clauses()
        body = self.parse_block()
        return FnImpl(
            name=name,
            params=params,
            ret_type=ret_type,
            effects=effects,
            modifies=modifies,
            requires=requires,
            ensures=ensures,
            body=body,
        )

    def parse_block(self) -> Tuple[Stmt, ...]:
        if self.depth >= MAX_PARSE_DEPTH:
            raise ParseError(f"Maximum block nesting depth ({MAX_PARSE_DEPTH}) exceeded")
        self.depth += 1
        try:
            self.expect("LBRACE")
            stmts: List[Stmt] = []
            while self.peek().kind != "RBRACE":
                stmts.append(self.parse_stmt())
            self.expect("RBRACE")
            return tuple(stmts)
        finally:
            self.depth -= 1

    def parse_stmt(self) -> Stmt:
        tok = self.peek()
        if tok.kind == "LET":
            self.advance()
            name = self.expect("IDENT").value
            type_name: Optional[str] = None
            if self.match("COLON"):
                type_name = self.expect("IDENT").value
            self.expect("ASSIGN")
            val = self.parse_expr()
            self.expect("SEMI")
            return LetStmt(name, type_name, val)

        if tok.kind == "IF":
            self.advance()
            cond = self.parse_expr()
            then_body = self.parse_block()
            else_body: Tuple[Stmt, ...] = ()
            if self.match("ELSE"):
                if self.peek().kind == "IF":
                    else_body = (self.parse_stmt(),)
                else:
                    else_body = self.parse_block()
            return IfStmt(cond, then_body, else_body)

        if tok.kind == "RETURN":
            self.advance()
            val = self.parse_expr()
            self.expect("SEMI")
            return ReturnStmt(val)

        # Mid-block expression statement with `;` executes as discarded binding; tail expression returns
        expr = self.parse_expr()
        had_semi = bool(self.match("SEMI"))
        if had_semi and self.peek().kind != "RBRACE":
            return LetStmt("_discard", None, expr)
        return ReturnStmt(expr)

    # --- Expressions (precedence climbing) ---

    def parse_expr(self) -> Expr:
        if self.depth >= MAX_PARSE_DEPTH:
            raise ParseError(f"Maximum expression nesting depth ({MAX_PARSE_DEPTH}) exceeded")
        self.depth += 1
        try:
            return self.parse_implies()
        finally:
            self.depth -= 1

    def parse_implies(self) -> Expr:
        left = self.parse_or()
        if self.match("FAT_ARROW"):
            right = self.parse_implies()  # right-associative
            return BinaryOp("=>", left, right)
        return left

    def parse_or(self) -> Expr:
        left = self.parse_and()
        while self.match("OR"):
            right = self.parse_and()
            left = BinaryOp("||", left, right)
        return left

    def parse_and(self) -> Expr:
        left = self.parse_equality()
        while self.match("AND"):
            right = self.parse_equality()
            left = BinaryOp("&&", left, right)
        return left

    def parse_equality(self) -> Expr:
        left = self.parse_comparison()
        while True:
            tok = self.match("EQ", "NEQ")
            if not tok:
                break
            right = self.parse_comparison()
            left = BinaryOp(tok.value, left, right)
        return left

    def parse_comparison(self) -> Expr:
        left = self.parse_additive()
        while True:
            tok = self.match("LT", "LE", "GT", "GE")
            if not tok:
                break
            right = self.parse_additive()
            left = BinaryOp(tok.value, left, right)
        return left

    def parse_additive(self) -> Expr:
        left = self.parse_multiplicative()
        while True:
            tok = self.match("PLUS", "MINUS")
            if not tok:
                break
            right = self.parse_multiplicative()
            left = BinaryOp(tok.value, left, right)
        return left

    def parse_multiplicative(self) -> Expr:
        left = self.parse_unary()
        while True:
            tok = self.match("STAR", "SLASH", "PERCENT")
            if not tok:
                break
            right = self.parse_unary()
            left = BinaryOp(tok.value, left, right)
        return left

    def parse_unary(self) -> Expr:
        tok = self.match("MINUS", "BANG")
        if tok:
            if tok.value == "-" and self.peek().kind == "INT" and self.peek().value == "9223372036854775808":
                self.advance()
                return IntLit(I64_MIN)
            operand = self.parse_unary()
            if tok.value == "-" and isinstance(operand, IntLit) and operand.value != I64_MIN:
                return IntLit(-operand.value)
            return UnaryOp(tok.value, operand)
        return self.parse_primary()

    def parse_primary(self) -> Expr:
        tok = self.peek()
        if tok.kind == "INT":
            self.advance()
            val = int(tok.value)
            if val > I64_MAX:
                raise ParseError(f"Integer literal {val} overflows i64 at {tok.line}:{tok.col}")
            return IntLit(val)
        if tok.kind == "TRUE":
            self.advance()
            return BoolLit(True)
        if tok.kind == "FALSE":
            self.advance()
            return BoolLit(False)
        if tok.kind == "IF":
            self.advance()
            cond = self.parse_expr()
            self.expect("LBRACE")
            then_e = self.parse_expr()
            self.expect("RBRACE")
            self.expect("ELSE")
            self.expect("LBRACE")
            else_e = self.parse_expr()
            self.expect("RBRACE")
            return IfExpr(cond, then_e, else_e)
        if tok.kind == "LPAREN":
            self.advance()
            inner = self.parse_expr()
            self.expect("RPAREN")
            return inner
        if tok.kind == "IDENT":
            self.advance()
            # Handle i64::MIN / i64::MAX
            if self.match("DCOLON"):
                const_name = self.expect("IDENT").value
                if tok.value == "i64" and const_name == "MIN":
                    return IntLit(I64_MIN)
                if tok.value == "i64" and const_name == "MAX":
                    return IntLit(I64_MAX)
                raise ParseError(
                    f"Unknown constant {tok.value}::{const_name} at {tok.line}:{tok.col}"
                )
            # Function call
            if self.match("LPAREN"):
                args: List[Expr] = []
                if self.peek().kind != "RPAREN":
                    while True:
                        args.append(self.parse_expr())
                        if not self.match("COMMA"):
                            break
                self.expect("RPAREN")
                return CallExpr(tok.value, tuple(args))
            return Var(tok.value)

        raise ParseError(
            f"Unexpected token {tok.kind} ({tok.value!r}) at {tok.line}:{tok.col}"
        )


def parse_spec(source: str) -> SpecFile:
    return Parser(tokenize(source)).parse_spec_file()


def parse_impl(source: str) -> ImplFile:
    return Parser(tokenize(source)).parse_impl_file()
