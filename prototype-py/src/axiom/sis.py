"""Specification Integrity System (SIS): Merkle hashing, lockfiles, consistency, refinement, and proof manifests."""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field
from datetime import datetime, UTC
from enum import StrEnum
from pathlib import Path
from typing import Any

import z3

from . import __version__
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
    ReturnStmt,
    SpecFile,
    Stmt,
    UnaryOp,
    Var,
)
from .vcgen import (
    FunctionVerifyResult,
    VerifyStatus,
    _make_var,
    check_validity,
    expr_to_z3,
    i64_bounds,
    z3_version_string,
)


# --- Canonical AST & Merkle Hashing ---

def _collect_callees(expr: Expr, out: set[str]) -> None:
    if isinstance(expr, CallExpr):
        out.add(expr.callee)
        for a in expr.args:
            _collect_callees(a, out)
    elif isinstance(expr, UnaryOp):
        _collect_callees(expr.operand, out)
    elif isinstance(expr, BinaryOp):
        _collect_callees(expr.left, out)
        _collect_callees(expr.right, out)
    elif isinstance(expr, IfExpr):
        _collect_callees(expr.cond, out)
        _collect_callees(expr.then_expr, out)
        _collect_callees(expr.else_expr, out)


def _canon_expr(expr: Expr, var_map: dict[str, str]) -> Any:
    if isinstance(expr, IntLit):
        return ["int", expr.value]
    if isinstance(expr, BoolLit):
        return ["bool", expr.value]
    if isinstance(expr, Var):
        return ["var", var_map.get(expr.name, expr.name)]
    if isinstance(expr, UnaryOp):
        return ["unary", expr.op, _canon_expr(expr.operand, var_map)]
    if isinstance(expr, BinaryOp):
        return ["bin", expr.op, _canon_expr(expr.left, var_map), _canon_expr(expr.right, var_map)]
    if isinstance(expr, IfExpr):
        return [
            "if_expr",
            _canon_expr(expr.cond, var_map),
            _canon_expr(expr.then_expr, var_map),
            _canon_expr(expr.else_expr, var_map),
        ]
    if isinstance(expr, CallExpr):
        return ["call", expr.callee, [_canon_expr(a, var_map) for a in expr.args]]
    raise ValueError(f"Unsupported expr in canonicalizer: {type(expr).__name__}")


def _canon_stmts(stmts: tuple[Stmt, ...], var_map: dict[str, str], local_counter: list[int]) -> Any:
    out = []
    local_map = dict(var_map)
    for stmt in stmts:
        if isinstance(stmt, LetStmt):
            val_c = _canon_expr(stmt.value, local_map)
            local_name = f"$l{local_counter[0]}"
            local_counter[0] += 1
            local_map[stmt.name] = local_name
            out.append(["let", local_name, stmt.type_name, val_c])
        elif isinstance(stmt, IfStmt):
            out.append([
                "if",
                _canon_expr(stmt.cond, local_map),
                _canon_stmts(stmt.then_body, local_map, local_counter),
                _canon_stmts(stmt.else_body, local_map, local_counter),
            ])
        elif isinstance(stmt, ReturnStmt):
            out.append(["return", _canon_expr(stmt.value, local_map)])
        else:
            raise ValueError(f"Unsupported stmt in canonicalizer: {type(stmt).__name__}")
    return out


def spec_merkle_hash(
    fn_spec: FnSpec,
    all_specs: dict[str, FnSpec],
    _visiting: set[str] | None = None,
) -> str:
    """Computes a canonical AST Merkle SHA-256 hash for a function specification.

    Immune to comments, whitespace, and parameter alpha-renaming; sensitive to
    any change in types, effects, modifies frame, contracts, or transitive callees.
    """
    visiting = set(_visiting) if _visiting else set()
    visiting.add(fn_spec.name)

    var_map = {p.name: f"$p{i}" for i, p in enumerate(fn_spec.params)}
    ens_map = dict(var_map)
    ens_map["result"] = "$result"

    callees: set[str] = set()
    for e in fn_spec.requires:
        _collect_callees(e, callees)
    for e in fn_spec.ensures:
        _collect_callees(e, callees)

    dep_hashes: dict[str, str] = {}
    for callee in sorted(callees):
        if callee in all_specs and callee not in visiting:
            dep_hashes[callee] = spec_merkle_hash(all_specs[callee], all_specs, visiting)

    canonical_obj = {
        "name": fn_spec.name,
        "params": [[p.type_name, p.mutable] for p in fn_spec.params],
        "ret_type": fn_spec.ret_type,
        "effects": sorted(set(fn_spec.effects)),
        "modifies": sorted(var_map.get(m, m) for m in fn_spec.modifies),
        "requires": [_canon_expr(r, var_map) for r in fn_spec.requires],
        "ensures": [_canon_expr(e, ens_map) for e in fn_spec.ensures],
        "deps": dep_hashes,
    }
    payload = json.dumps(canonical_obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def impl_canonical_hash(fn_impl: FnImpl) -> str:
    """Computes a canonical AST SHA-256 hash for a function implementation."""
    var_map = {p.name: f"$p{i}" for i, p in enumerate(fn_impl.params)}
    ens_map = dict(var_map)
    ens_map["result"] = "$result"
    canonical_obj = {
        "name": fn_impl.name,
        "params": [[p.type_name, p.mutable] for p in fn_impl.params],
        "ret_type": fn_impl.ret_type,
        "effects": sorted(set(fn_impl.effects)),
        "modifies": sorted(var_map.get(m, m) for m in fn_impl.modifies),
        "requires": [_canon_expr(r, var_map) for r in fn_impl.requires],
        "ensures": [_canon_expr(e, ens_map) for e in fn_impl.ensures],
        "body": _canon_stmts(fn_impl.body, var_map, [0]),
    }
    payload = json.dumps(canonical_obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


# --- Approval Lockfile (.sis.lock) ---

@dataclass
class ApprovalCheckResult:
    approved: bool
    errors: list[str] = field(default_factory=list)


def approve_spec_file(
    spec_file: SpecFile,
    lock_path: Path,
    approver: str = "spec-owner",
) -> dict[str, Any]:
    """Writes or updates a .sis.lock approval registry for all functions in spec_file."""
    all_specs = {fn.name: fn for fn in spec_file.functions}
    now = datetime.now(UTC).isoformat()
    lock_data: dict[str, Any] = {
        "format_version": "0.2",
        "functions": {},
    }
    for fn in spec_file.functions:
        lock_data["functions"][fn.name] = {
            "version": fn.version,
            "spec_merkle_hash": spec_merkle_hash(fn, all_specs),
            "approver": approver,
            "approved_at": now,
            "status": "Approved",
        }
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    lock_path.write_text(json.dumps(lock_data, indent=2) + "\n", encoding="utf-8")
    return lock_data


def check_spec_approval(spec_file: SpecFile, lock_path: Path) -> ApprovalCheckResult:
    """Checks that every function in spec_file has a matching Approved entry in .sis.lock."""
    if not lock_path.exists():
        return ApprovalCheckResult(
            approved=False,
            errors=[f"Approval lockfile not found: {lock_path}"],
        )
    lock_data = json.loads(lock_path.read_text(encoding="utf-8"))
    locked_fns = lock_data.get("functions", {})
    all_specs = {fn.name: fn for fn in spec_file.functions}
    errors: list[str] = []

    for fn in spec_file.functions:
        current_hash = spec_merkle_hash(fn, all_specs)
        if fn.name not in locked_fns:
            errors.append(
                f"Specification {fn.name!r} is not present in approval lockfile; approval required."
            )
            continue
        entry = locked_fns[fn.name]
        if entry.get("status") != "Approved":
            errors.append(
                f"Specification {fn.name!r} has status {entry.get('status')!r}, expected 'Approved'."
            )
        if entry.get("spec_merkle_hash") != current_hash:
            errors.append(
                f"Specification {fn.name!r} Merkle hash mismatch: "
                f"lockfile={entry.get('spec_merkle_hash')[:12]}... vs current={current_hash[:12]}... "
                f"(new approval required)."
            )

    return ApprovalCheckResult(approved=(len(errors) == 0), errors=errors)


# --- Specification Consistency Checking ---

class ConsistencyStatus(StrEnum):
    CONSISTENT = "Consistent"
    CONTRADICTORY = "Contradictory"
    UNCONFIRMED = "Unconfirmed"


@dataclass
class ConsistencyResult:
    name: str
    status: ConsistencyStatus
    reason: str = ""


def check_spec_consistency(
    fn_spec: FnSpec,
    *,
    timeout_ms: int = 5000,
    force_unknown: bool = False,
) -> ConsistencyResult:
    """Checks precondition satisfiability and postcondition non-contradiction."""
    param_vars = {p.name: _make_var(p.name, p.type_name) for p in fn_spec.params}
    bounds = [i64_bounds(param_vars[p.name]) for p in fn_spec.params if p.type_name == "i64"]
    pre_z3 = [expr_to_z3(r, param_vars) for r in fn_spec.requires]

    if force_unknown:
        return ConsistencyResult(
            name=fn_spec.name,
            status=ConsistencyStatus.UNCONFIRMED,
            reason="Solver returned unknown during consistency check",
        )

    # 1. Precondition satisfiability: exists x. bounds(x) && P(x)
    s_pre = z3.Solver()
    s_pre.set("timeout", timeout_ms)
    for c in bounds + pre_z3:
        s_pre.add(c)
    res_pre = s_pre.check()
    if res_pre == z3.unsat:
        return ConsistencyResult(
            name=fn_spec.name,
            status=ConsistencyStatus.CONTRADICTORY,
            reason="Precondition is unsatisfiable (no valid inputs exist).",
        )
    if res_pre == z3.unknown:
        return ConsistencyResult(
            name=fn_spec.name,
            status=ConsistencyStatus.UNCONFIRMED,
            reason=f"Precondition satisfiability unknown: {s_pre.reason_unknown()}",
        )

    # 2. Postcondition realizability: exists x, result. bounds(x) && bounds(result) && P(x) && Q(x, result)
    result_var = _make_var("result", fn_spec.ret_type)
    ens_env = dict(param_vars)
    ens_env["result"] = result_var
    ens_z3 = [expr_to_z3(e, ens_env) for e in fn_spec.ensures]

    s_post = z3.Solver()
    s_post.set("timeout", timeout_ms)
    for c in bounds + pre_z3 + ens_z3:
        s_post.add(c)
    if fn_spec.ret_type == "i64":
        s_post.add(i64_bounds(result_var))
    res_post = s_post.check()
    if res_post == z3.unsat:
        return ConsistencyResult(
            name=fn_spec.name,
            status=ConsistencyStatus.CONTRADICTORY,
            reason="Postcondition is contradictory / unsatisfiable under precondition.",
        )
    if res_post == z3.unknown:
        return ConsistencyResult(
            name=fn_spec.name,
            status=ConsistencyStatus.UNCONFIRMED,
            reason=f"Postcondition realizability unknown: {s_post.reason_unknown()}",
        )

    return ConsistencyResult(name=fn_spec.name, status=ConsistencyStatus.CONSISTENT)


# --- Formal Refinement Checking (S' <= S) ---

@dataclass
class RefinementResult:
    name: str
    is_refinement: bool
    status: VerifyStatus
    reasons: list[str] = field(default_factory=list)
    counterexamples: dict[str, dict[str, object]] = field(default_factory=dict)


def check_refinement(
    old_spec: FnSpec,
    new_spec: FnSpec,
    *,
    timeout_ms: int = 5000,
    force_unknown: bool = False,
) -> RefinementResult:
    """Checks whether new_spec (S') is a valid behavioral refinement of old_spec (S):
      1. Signature compatibility
      2. Effect subtyping: E' <= E
      3. Frame preservation: M' <= M
      4. Precondition weakening: P => P'
      5. Conditional postcondition strengthening: (P && Q') => Q
    """
    reasons: list[str] = []
    counterexamples: dict[str, dict[str, object]] = {}

    if len(old_spec.params) != len(new_spec.params):
        return RefinementResult(
            name=old_spec.name,
            is_refinement=False,
            status=VerifyStatus.REFUTED,
            reasons=["Parameter count changed."],
        )
    for op, np in zip(old_spec.params, new_spec.params, strict=True):
        if op.type_name != np.type_name:
            return RefinementResult(
                name=old_spec.name,
                is_refinement=False,
                status=VerifyStatus.REFUTED,
                reasons=[f"Parameter type changed: {op.type_name} -> {np.type_name}."],
            )
    if old_spec.ret_type != new_spec.ret_type:
        return RefinementResult(
            name=old_spec.name,
            is_refinement=False,
            status=VerifyStatus.REFUTED,
            reasons=[f"Return type changed: {old_spec.ret_type} -> {new_spec.ret_type}."],
        )

    # 2. Effect subtyping: E' <= E
    old_effects = set(old_spec.effects)
    new_effects = set(new_spec.effects)
    if not new_effects.issubset(old_effects):
        added = sorted(new_effects - old_effects)
        reasons.append(f"Effect set expanded (not allowed in refinement): added {added}")

    # 3. Frame preservation: M' <= M (positional)
    old_pos = {p.name: i for i, p in enumerate(old_spec.params)}
    new_pos = {p.name: i for i, p in enumerate(new_spec.params)}
    old_mod = {old_pos[m] for m in old_spec.modifies if m in old_pos}
    new_mod = {new_pos[m] for m in new_spec.modifies if m in new_pos}
    if not new_mod.issubset(old_mod):
        reasons.append("Modifies frame expanded (not allowed in refinement).")

    # Map both specs' parameters onto shared Z3 variables (alpha-equivalent)
    shared_vars = [_make_var(op.name, op.type_name) for op in old_spec.params]
    old_env = {op.name: v for op, v in zip(old_spec.params, shared_vars, strict=True)}
    new_env = {np.name: v for np, v in zip(new_spec.params, shared_vars, strict=True)}
    sym_vars = dict(old_env)

    bounds = [
        i64_bounds(v) for op, v in zip(old_spec.params, shared_vars, strict=True) if op.type_name == "i64"
    ]

    p_old = z3.And(*[expr_to_z3(r, old_env) for r in old_spec.requires]) if old_spec.requires else z3.BoolVal(True)
    p_new = z3.And(*[expr_to_z3(r, new_env) for r in new_spec.requires]) if new_spec.requires else z3.BoolVal(True)

    # 4. Precondition weakening: bounds && P_old => P_new
    pre_check = check_validity(
        [*bounds, p_old],
        p_new,
        sym_vars,
        "precondition_weakening",
        timeout_ms=timeout_ms,
        force_unknown=force_unknown,
    )
    if pre_check.status == VerifyStatus.REFUTED:
        reasons.append("Precondition strengthened: proposed spec rejects previously valid inputs.")
        if pre_check.counterexample is not None:
            counterexamples["precondition_strengthened"] = pre_check.counterexample
    elif pre_check.status == VerifyStatus.UNKNOWN:
        reasons.append(f"Precondition refinement unknown: {pre_check.reason}")

    # 5. Conditional postcondition strengthening: bounds && P_old && Q_new => Q_old
    result_var = _make_var("result", old_spec.ret_type)
    old_ens_env = dict(old_env)
    old_ens_env["result"] = result_var
    new_ens_env = dict(new_env)
    new_ens_env["result"] = result_var
    post_sym_vars = dict(sym_vars)
    post_sym_vars["result"] = result_var

    post_bounds = list(bounds)
    if old_spec.ret_type == "i64":
        post_bounds.append(i64_bounds(result_var))

    q_old = z3.And(*[expr_to_z3(e, old_ens_env) for e in old_spec.ensures]) if old_spec.ensures else z3.BoolVal(True)
    q_new = z3.And(*[expr_to_z3(e, new_ens_env) for e in new_spec.ensures]) if new_spec.ensures else z3.BoolVal(True)

    post_check = check_validity(
        [*post_bounds, p_old, q_new],
        q_old,
        post_sym_vars,
        "postcondition_strengthening",
        timeout_ms=timeout_ms,
        force_unknown=force_unknown,
    )
    if post_check.status == VerifyStatus.REFUTED:
        reasons.append("Postcondition weakened: proposed spec permits outputs forbidden by approved spec.")
        if post_check.counterexample is not None:
            counterexamples["postcondition_weakened"] = post_check.counterexample
    elif post_check.status == VerifyStatus.UNKNOWN:
        reasons.append(f"Postcondition refinement unknown: {post_check.reason}")

    if not reasons:
        return RefinementResult(
            name=old_spec.name,
            is_refinement=True,
            status=VerifyStatus.VERIFIED,
        )

    if (
        pre_check.status == VerifyStatus.UNKNOWN or post_check.status == VerifyStatus.UNKNOWN
    ) and not counterexamples and new_effects.issubset(old_effects) and new_mod.issubset(old_mod):
        final_status = VerifyStatus.UNKNOWN
    else:
        final_status = VerifyStatus.REFUTED

    return RefinementResult(
        name=old_spec.name,
        is_refinement=False,
        status=final_status,
        reasons=reasons,
        counterexamples=counterexamples,
    )


# --- Proof Artifact Manifest (.proof.json) & Independent Validator ---

def _compute_manifest_hash(manifest_body: dict[str, Any]) -> str:
    payload = json.dumps(manifest_body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def write_proof_artifact(
    spec_file: SpecFile,
    impl_file: ImplFile,
    verify_results: list[FunctionVerifyResult],
    proof_path: Path,
    verification_level: str = "Contracted",
) -> dict[str, Any]:
    """Creates and writes a cryptographically bound .proof.json manifest."""
    all_specs = {fn.name: fn for fn in spec_file.functions}
    all_impls = {fn.name: fn for fn in impl_file.functions}

    fn_entries: dict[str, Any] = {}
    overall_verified = True

    for vr in verify_results:
        if vr.status != VerifyStatus.VERIFIED:
            overall_verified = False
        fn_entries[vr.name] = {
            "status": vr.status.value,
            "spec_version": all_specs[vr.name].version,
            "spec_merkle_hash": spec_merkle_hash(all_specs[vr.name], all_specs),
            "impl_canonical_hash": impl_canonical_hash(all_impls[vr.name]),
            "vc_hash": vr.vc_hash,
            "obligations_count": len(vr.obligations),
        }

    body: dict[str, Any] = {
        "format_version": "0.2",
        "verifier_version": __version__,
        "solver_version": z3_version_string(),
        "verification_level": verification_level if overall_verified else "Unverified",
        "overall_status": "Verified" if overall_verified else "NotVerified",
        "trusted_assumptions": [],
        "functions": fn_entries,
    }
    manifest = dict(body)
    manifest["proof_hash"] = _compute_manifest_hash(body)

    proof_path.parent.mkdir(parents=True, exist_ok=True)
    proof_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest


@dataclass
class ProofValidationResult:
    valid: bool
    errors: list[str] = field(default_factory=list)


def validate_proof_artifact(
    spec_file: SpecFile,
    impl_file: ImplFile,
    lock_path: Path,
    proof_path: Path,
) -> ProofValidationResult:
    """Independently validates that a .proof.json artifact is untampered, approved, and fresh."""
    errors: list[str] = []

    # 1. Check SIS approval lockfile first
    approval = check_spec_approval(spec_file, lock_path)
    if not approval.approved:
        errors.extend(approval.errors)

    if not proof_path.exists():
        errors.append(f"Proof artifact not found: {proof_path}")
        return ProofValidationResult(valid=False, errors=errors)

    manifest = json.loads(proof_path.read_text(encoding="utf-8"))
    recorded_hash = manifest.get("proof_hash")
    body = {k: v for k, v in manifest.items() if k != "proof_hash"}
    expected_hash = _compute_manifest_hash(body)

    # 2. Tamper check
    if recorded_hash != expected_hash:
        errors.append("Proof artifact integrity hash mismatch (artifact tampered or corrupted).")

    # 3. Verifier version & overall status
    if manifest.get("verifier_version") != __version__:
        errors.append(
            f"Proof artifact verifier version mismatch: "
            f"{manifest.get('verifier_version')!r} != {__version__!r}."
        )
    if manifest.get("overall_status") != "Verified":
        errors.append(
            f"Proof artifact does not have Verified status (got {manifest.get('overall_status')!r})."
        )

    # 4. Bind every function to current spec & impl hashes
    all_specs = {fn.name: fn for fn in spec_file.functions}
    all_impls = {fn.name: fn for fn in impl_file.functions}
    fn_entries = manifest.get("functions", {})

    if not all_impls:
        errors.append("Implementation file contains no functions to validate.")
    for name, fn_impl in all_impls.items():
        if name not in fn_entries:
            errors.append(f"Function {name!r} missing from proof artifact.")
            continue
        entry = fn_entries[name]
        if entry.get("status") != "Verified":
            errors.append(
                f"Function {name!r} is not Verified in proof artifact (status={entry.get('status')!r})."
            )
        if name in all_specs:
            curr_spec_hash = spec_merkle_hash(all_specs[name], all_specs)
            if entry.get("spec_merkle_hash") != curr_spec_hash:
                errors.append(
                    f"Proof invalidated for {name!r}: specification has changed since proof was generated."
                )
        curr_impl_hash = impl_canonical_hash(fn_impl)
        if entry.get("impl_canonical_hash") != curr_impl_hash:
            errors.append(
                f"Proof invalidated for {name!r}: implementation has changed since proof was generated."
            )

    return ProofValidationResult(valid=(len(errors) == 0), errors=errors)
