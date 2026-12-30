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
from .governance import (
    GovernanceError,
    load_key_registry,
    registry_canonical_hash,
    sign_approval_entry,
    verify_approval_signature,
)
from .proof_checker import ProofCertificationResult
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


def _canon_expr(expr: Expr, var_map: dict[str, str]) -> str:
    if isinstance(expr, IntLit):
        return f"(int {expr.value})"
    if isinstance(expr, BoolLit):
        return "(bool true)" if expr.value else "(bool false)"
    if isinstance(expr, Var):
        return f"(var {var_map.get(expr.name, expr.name)})"
    if isinstance(expr, UnaryOp):
        return f"(un {expr.op} {_canon_expr(expr.operand, var_map)})"
    if isinstance(expr, BinaryOp):
        return f"(bin {expr.op} {_canon_expr(expr.left, var_map)} {_canon_expr(expr.right, var_map)})"
    if isinstance(expr, IfExpr):
        return (
            f"(if {_canon_expr(expr.cond, var_map)} "
            f"{_canon_expr(expr.then_expr, var_map)} "
            f"{_canon_expr(expr.else_expr, var_map)})"
        )
    if isinstance(expr, CallExpr):
        args_s = " ".join(_canon_expr(a, var_map) for a in expr.args)
        return f"(call {expr.callee} {args_s})"
    raise ValueError(f"Unsupported expr in canonicalizer: {type(expr).__name__}")


def _canon_stmts(stmts: tuple[Stmt, ...], var_map: dict[str, str], local_counter: list[int]) -> str:
    parts: list[str] = []
    local_map = dict(var_map)
    for stmt in stmts:
        if isinstance(stmt, LetStmt):
            val_c = _canon_expr(stmt.value, local_map)
            local_name = f"$l{local_counter[0]}"
            local_counter[0] += 1
            local_map[stmt.name] = local_name
            tstr = stmt.type_name if stmt.type_name is not None else "_"
            parts.append(f"(let {local_name} {tstr} {val_c})")
        elif isinstance(stmt, IfStmt):
            cc = _canon_expr(stmt.cond, local_map)
            tc = _canon_stmts(stmt.then_body, local_map, local_counter)
            ec = _canon_stmts(stmt.else_body, local_map, local_counter)
            parts.append(f"(if {cc} [{tc}] [{ec}])")
        elif isinstance(stmt, ReturnStmt):
            parts.append(f"(ret {_canon_expr(stmt.value, local_map)})")
        else:
            raise ValueError(f"Unsupported stmt in canonicalizer: {type(stmt).__name__}")
    return ";".join(parts)


def spec_merkle_hash(
    fn_spec: FnSpec,
    all_specs: dict[str, FnSpec],
    _visiting: set[str] | None = None,
) -> str:
    """Computes a canonical AST Merkle SHA-256 hash for a function specification.

    Byte-identical to native Blood `blood.axiom.spec_merkle_hash`: immune to
    comments, whitespace, and parameter alpha-renaming; sensitive to any change
    in types, effects, modifies frame, contracts, or transitive callees.
    """
    visiting = set(_visiting) if _visiting else set()
    visiting.add(fn_spec.name)

    var_map = {p.name: f"$p{i}" for i, p in enumerate(fn_spec.params)}
    param_parts = [f"{p.type_name}:{'mut' if p.mutable else 'imm'}" for p in fn_spec.params]
    ens_map = dict(var_map)
    ens_map["result"] = "$result"

    callees: set[str] = set()
    for e in fn_spec.requires:
        _collect_callees(e, callees)
    for e in fn_spec.ensures:
        _collect_callees(e, callees)

    dep_parts: list[str] = []
    for callee in sorted(callees):
        if callee in all_specs and callee not in visiting:
            dh = spec_merkle_hash(all_specs[callee], all_specs, visiting)
            dep_parts.append(f"{callee}={dh}")

    eff_parts = sorted(set(fn_spec.effects))
    mod_parts = sorted({var_map.get(m, m) for m in fn_spec.modifies})
    req_parts = [_canon_expr(r, var_map) for r in fn_spec.requires]
    ens_parts = [_canon_expr(e, ens_map) for e in fn_spec.ensures]

    canonical = (
        f"fn={fn_spec.name}|params={','.join(param_parts)}|ret={fn_spec.ret_type}"
        f"|eff={','.join(eff_parts)}|mod={','.join(mod_parts)}"
        f"|req={';'.join(req_parts)}|ens={';'.join(ens_parts)}|deps={','.join(dep_parts)}"
    )
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def impl_canonical_hash(fn_impl: FnImpl) -> str:
    """Computes a canonical AST SHA-256 hash for a function implementation.

    Byte-identical to native Blood `blood.axiom.impl_canonical_hash`.
    """
    var_map = {p.name: f"$p{i}" for i, p in enumerate(fn_impl.params)}
    param_parts = [f"{p.type_name}:{'mut' if p.mutable else 'imm'}" for p in fn_impl.params]
    ens_map = dict(var_map)
    ens_map["result"] = "$result"
    eff_parts = sorted(set(fn_impl.effects))
    req_parts = [_canon_expr(r, var_map) for r in fn_impl.requires]
    ens_parts = [_canon_expr(e, ens_map) for e in fn_impl.ensures]
    body_canon = _canon_stmts(fn_impl.body, var_map, [0])

    canonical = (
        f"impl={fn_impl.name}|params={','.join(param_parts)}|ret={fn_impl.ret_type}"
        f"|eff={','.join(eff_parts)}|req={';'.join(req_parts)}|ens={';'.join(ens_parts)}"
        f"|body={body_canon}"
    )
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


# --- Approval Lockfile (.sis.lock) ---

@dataclass
class ApprovalCheckResult:
    approved: bool
    authenticated: bool = False
    errors: list[str] = field(default_factory=list)


def approve_spec_file(
    spec_file: SpecFile,
    lock_path: Path,
    approver: str = "spec-owner",
    *,
    key_path: Path | None = None,
    key_id: str | None = None,
    keys_path: Path | None = None,
    config_hash: str = "",
    prev_spec: SpecFile | None = None,
    allow_breaking: bool = False,
    co_sign: bool = False,
    project_id: str = "default",
    policy_version: int = 1,
    registry_hash: str = "",
) -> dict[str, Any]:
    """Writes or co-signs a .sis.lock approval registry for all functions in spec_file.

    When `keys_path` is provided, binds `project_id`, `policy_version`, and
    `registry_canonical_hash` directly from `.sis.keys.json` into both the lockfile
    and the Ed25519 signature payload.
    """
    all_specs = {fn.name: fn for fn in spec_file.functions}

    if keys_path is not None:
        reg = load_key_registry(keys_path)
        project_id = reg.project_id
        policy_version = reg.policy_version
        registry_hash = registry_canonical_hash(reg)

    # Transactional refinement gate when updating an existing specification
    if prev_spec is not None and not allow_breaking:
        for old_fn in prev_spec.functions:
            if old_fn.name not in all_specs:
                raise GovernanceError(
                    f"Breaking change blocked: function {old_fn.name!r} removed from specification "
                    f"(pass allow_breaking=True to override)."
                )
            ref = check_refinement(old_fn, all_specs[old_fn.name])
            if not ref.is_refinement:
                details = "; ".join(ref.reasons)
                raise GovernanceError(
                    f"Breaking change blocked for {old_fn.name!r} ({ref.status.value}): {details}"
                )

    seed_hex: str | None = None
    signer_id = key_id or approver
    if key_path is not None:
        if not key_path.exists():
            raise GovernanceError(f"Signing key file not found: {key_path}")
        seed_hex = key_path.read_text(encoding="utf-8").strip()

    existing_fns: dict[str, Any] = {}
    if co_sign and lock_path.exists():
        existing_data = json.loads(lock_path.read_text(encoding="utf-8"))
        if (
            existing_data.get("project_id", "default") == project_id
            and int(existing_data.get("policy_version", 1)) == policy_version
            and str(existing_data.get("registry_hash", "")) == registry_hash
        ):
            existing_fns = existing_data.get("functions", {})

    now = datetime.now(UTC).isoformat()
    lock_data: dict[str, Any] = {
        "format_version": "0.3",
        "project_id": project_id,
        "policy_version": policy_version,
        "registry_hash": registry_hash,
        "config_hash": config_hash,
        "functions": {},
    }
    for fn in spec_file.functions:
        m_hash = spec_merkle_hash(fn, all_specs)
        sigs: list[dict[str, str]] = []
        if co_sign and fn.name in existing_fns:
            prev_entry = existing_fns[fn.name]
            if (
                prev_entry.get("spec_merkle_hash") == m_hash
                and prev_entry.get("version") == fn.version
                and bool(prev_entry.get("breaking_change", False)) == allow_breaking
            ):
                sigs = [
                    s
                    for s in prev_entry.get("signatures", [])
                    if isinstance(s, dict) and s.get("key_id") != signer_id
                ]
        if seed_hex is not None:
            sig_hex = sign_approval_entry(
                seed_hex,
                fn_name=fn.name,
                version=fn.version,
                spec_merkle_hash=m_hash,
                config_hash=config_hash,
                key_id=signer_id,
                breaking_change=allow_breaking,
                project_id=project_id,
                policy_version=policy_version,
                registry_hash=registry_hash,
            )
            sigs.append({"key_id": signer_id, "signature_hex": sig_hex})
        lock_data["functions"][fn.name] = {
            "version": fn.version,
            "spec_merkle_hash": m_hash,
            "approver": signer_id,
            "approved_at": now,
            "status": "Approved",
            "breaking_change": allow_breaking,
            "signatures": sigs,
        }
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    lock_path.write_text(json.dumps(lock_data, indent=2) + "\n", encoding="utf-8")
    return lock_data


def check_spec_approval(
    spec_file: SpecFile,
    lock_path: Path,
    *,
    keys_path: Path | None = None,
    config_hash: str = "",
    expected_registry_hash: str = "",
) -> ApprovalCheckResult:
    """Checks that every function in spec_file has a matching Approved entry in .sis.lock.

    When `keys_path` is provided, cryptographically enforces Ed25519 signatures from at least
    `min_approvals` distinct non-revoked authorized keys in `.sis.keys.json`, bound to
    `project_id` and `policy_version`.
    """
    if not lock_path.exists():
        return ApprovalCheckResult(
            approved=False,
            authenticated=False,
            errors=[f"Approval lockfile not found: {lock_path}"],
        )
    lock_data = json.loads(lock_path.read_text(encoding="utf-8"))
    locked_fns = lock_data.get("functions", {})
    all_specs = {fn.name: fn for fn in spec_file.functions}
    errors: list[str] = []

    if config_hash and lock_data.get("config_hash", "") != config_hash:
        errors.append(
            "Config hash mismatch between active config and approval lockfile (re-approval required)."
        )

    registry = None
    reg_hash = ""
    if expected_registry_hash and keys_path is None:
        return ApprovalCheckResult(
            approved=False,
            authenticated=False,
            errors=["expected_registry_hash specified, but no trusted key registry (--keys) was provided."],
        )
    if keys_path is not None:
        try:
            registry = load_key_registry(keys_path)
            reg_hash = registry_canonical_hash(registry)
        except GovernanceError as exc:
            return ApprovalCheckResult(approved=False, authenticated=False, errors=[str(exc)])
        if expected_registry_hash and reg_hash != expected_registry_hash:
            errors.append(
                f"Trusted key registry hash mismatch: expected {expected_registry_hash[:12]}..., "
                f"got {reg_hash[:12]}... (possible registry substitution or tampering)."
            )
        lock_reg_hash = str(lock_data.get("registry_hash", "")).strip()
        if not lock_reg_hash:
            errors.append(
                "Missing or empty registry_hash in approval lockfile "
                "(signed approvals require mandatory key-registry fingerprint binding)."
            )
        elif lock_reg_hash != reg_hash:
            errors.append(
                f"Lockfile registry_hash ({lock_reg_hash[:12]}...) does not match current trusted "
                f"key registry ({reg_hash[:12]}...); re-approval required."
            )
        lock_proj = str(lock_data.get("project_id", "default"))
        if lock_proj != registry.project_id:
            errors.append(
                f"Cross-project replay blocked: lockfile project_id={lock_proj!r} != registry project_id={registry.project_id!r}."
            )
        lock_pol = int(lock_data.get("policy_version", 1))
        if lock_pol != registry.policy_version:
            errors.append(
                f"Governance policy version mismatch: lockfile policy_version={lock_pol} != registry policy_version={registry.policy_version}."
            )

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
            rec = str(entry.get("spec_merkle_hash", ""))
            errors.append(
                f"Specification {fn.name!r} Merkle hash mismatch: "
                f"lockfile={rec[:12]}... vs current={current_hash[:12]}... "
                f"(new approval required)."
            )
        if registry is not None:
            raw_sigs = entry.get("signatures", [])
            valid_signers: set[str] = set()
            breaking = bool(entry.get("breaking_change", False))
            lock_cfg = str(lock_data.get("config_hash", ""))
            entry_ver = str(entry.get("version", fn.version))
            if entry_ver != fn.version:
                errors.append(
                    f"Specification {fn.name!r} version mismatch: lockfile={entry_ver!r} vs spec={fn.version!r}."
                )
            if isinstance(raw_sigs, list):
                for sig_item in raw_sigs:
                    if not isinstance(sig_item, dict):
                        continue
                    kid = str(sig_item.get("key_id", ""))
                    sig_hex = str(sig_item.get("signature_hex", ""))
                    if kid in registry.revoked_keys:
                        continue
                    auth_key = registry.authorized_keys.get(kid)
                    if auth_key is None:
                        continue
                    if verify_approval_signature(
                        auth_key.public_key_hex,
                        sig_hex,
                        fn_name=fn.name,
                        version=fn.version,
                        spec_merkle_hash=current_hash,
                        config_hash=lock_cfg,
                        key_id=kid,
                        breaking_change=breaking,
                        project_id=registry.project_id,
                        policy_version=registry.policy_version,
                        registry_hash=reg_hash,
                    ):
                        valid_signers.add(kid)
            if len(valid_signers) < registry.min_approvals:
                errors.append(
                    f"Specification {fn.name!r} lacks required Ed25519 approvals: "
                    f"got {len(valid_signers)} valid non-revoked authorized signature(s), need {registry.min_approvals}."
                )

    ok = len(errors) == 0
    return ApprovalCheckResult(
        approved=ok,
        authenticated=(ok and registry is not None),
        errors=errors,
    )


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
    signature_status: VerifyStatus = VerifyStatus.VERIFIED
    precondition_status: VerifyStatus = VerifyStatus.VERIFIED
    postcondition_status: VerifyStatus = VerifyStatus.VERIFIED
    effects_status: VerifyStatus = VerifyStatus.VERIFIED
    frame_status: VerifyStatus = VerifyStatus.VERIFIED
    reasons: list[str] = field(default_factory=list)
    counterexamples: dict[str, dict[str, object]] = field(default_factory=dict)


def _aggregate_refinement_status(*statuses: VerifyStatus) -> VerifyStatus:
    """Strict three-valued aggregation: REFUTED > UNKNOWN > VERIFIED."""
    if any(s == VerifyStatus.REFUTED for s in statuses):
        return VerifyStatus.REFUTED
    if any(s == VerifyStatus.UNKNOWN for s in statuses):
        return VerifyStatus.UNKNOWN
    return VerifyStatus.VERIFIED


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
            signature_status=VerifyStatus.REFUTED,
            precondition_status=VerifyStatus.UNKNOWN,
            postcondition_status=VerifyStatus.UNKNOWN,
            reasons=["Parameter count changed."],
        )
    for op, np in zip(old_spec.params, new_spec.params, strict=True):
        if op.type_name != np.type_name:
            return RefinementResult(
                name=old_spec.name,
                is_refinement=False,
                status=VerifyStatus.REFUTED,
                signature_status=VerifyStatus.REFUTED,
                precondition_status=VerifyStatus.UNKNOWN,
                postcondition_status=VerifyStatus.UNKNOWN,
                reasons=[f"Parameter type changed: {op.type_name} -> {np.type_name}."],
            )
    if old_spec.ret_type != new_spec.ret_type:
        return RefinementResult(
            name=old_spec.name,
            is_refinement=False,
            status=VerifyStatus.REFUTED,
            signature_status=VerifyStatus.REFUTED,
            precondition_status=VerifyStatus.UNKNOWN,
            postcondition_status=VerifyStatus.UNKNOWN,
            reasons=[f"Return type changed: {old_spec.ret_type} -> {new_spec.ret_type}."],
        )
    sig_status = VerifyStatus.VERIFIED

    # 2. Effect subtyping: E' <= E
    old_effects = set(old_spec.effects)
    new_effects = set(new_spec.effects)
    effects_status = VerifyStatus.VERIFIED
    if not new_effects.issubset(old_effects):
        effects_status = VerifyStatus.REFUTED
        added = sorted(new_effects - old_effects)
        reasons.append(f"Effect set expanded (not allowed in refinement): added {added}")

    # 3. Frame preservation: M' <= M (positional)
    old_pos = {p.name: i for i, p in enumerate(old_spec.params)}
    new_pos = {p.name: i for i, p in enumerate(new_spec.params)}
    old_mod = {old_pos[m] for m in old_spec.modifies if m in old_pos}
    new_mod = {new_pos[m] for m in new_spec.modifies if m in new_pos}
    frame_status = VerifyStatus.VERIFIED
    if not new_mod.issubset(old_mod):
        frame_status = VerifyStatus.REFUTED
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

    final_status = _aggregate_refinement_status(
        sig_status,
        pre_check.status,
        post_check.status,
        effects_status,
        frame_status,
    )

    return RefinementResult(
        name=old_spec.name,
        is_refinement=(final_status == VerifyStatus.VERIFIED),
        status=final_status,
        signature_status=sig_status,
        precondition_status=pre_check.status,
        postcondition_status=post_check.status,
        effects_status=effects_status,
        frame_status=frame_status,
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
    *,
    certification: ProofCertificationResult | None = None,
    authenticated_approval: bool = False,
    config_hash: str = "",
    extra_trusted_assumptions: list[str] | None = None,
) -> dict[str, Any]:
    """Creates and writes a cryptographically bound .proof.json manifest.

    Explicitly separates:
      - `ProofChecked`: Every VC has an Alethe certificate independently verified by Carcara.
      - `SolverVerified`: SMT solver reported `unsat` (provenance bound; no external proof checker).
      - `NotVerified`: One or more obligations were Refuted or Unknown.
    """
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

    is_proof_checked = bool(
        overall_verified and certification is not None and certification.proof_checked
    )
    if is_proof_checked:
        overall_status = "ProofChecked"
    elif overall_verified:
        overall_status = "SolverVerified"
    else:
        overall_status = "NotVerified"

    assumptions: list[str] = []
    if not is_proof_checked:
        assumptions.append("smt_solver_unverified_proof")
    if not authenticated_approval:
        assumptions.append("governance:unsigned_approval")
    if extra_trusted_assumptions:
        for item in extra_trusted_assumptions:
            if item not in assumptions:
                assumptions.append(item)

    cert_summary: dict[str, Any] | None = None
    if certification is not None:
        cert_summary = {
            "proof_checked": certification.proof_checked,
            "checker_version": certification.checker_version,
            "obligations": [
                {
                    "label": ob.label,
                    "cvc5_status": ob.cvc5_status,
                    "alethe_sha256": ob.alethe_sha256,
                    "carcara_valid": ob.carcara_valid,
                }
                for ob in certification.obligations
            ],
        }

    body: dict[str, Any] = {
        "format_version": "0.3",
        "verifier_version": __version__,
        "solver_version": z3_version_string(),
        "config_hash": config_hash,
        "verification_level": verification_level if overall_verified else "Unverified",
        "overall_status": overall_status,
        "proof_checked": is_proof_checked,
        "authenticated_approval": authenticated_approval,
        "trusted_assumptions": assumptions,
        "proof_certificates": cert_summary,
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
    proof_checked: bool = False
    authenticated_approval: bool = False
    errors: list[str] = field(default_factory=list)


def validate_proof_artifact(
    spec_file: SpecFile,
    impl_file: ImplFile,
    lock_path: Path,
    proof_path: Path,
    *,
    keys_path: Path | None = None,
    config_hash: str = "",
    require_proof_checked: bool = False,
    expected_registry_hash: str = "",
) -> ProofValidationResult:
    """Validates a .proof.json provenance manifest (tamper, approval, signatures, and freshness)."""
    errors: list[str] = []

    # 1. Check SIS approval lockfile (and Ed25519 signatures + registry trust root when keys_path is provided)
    approval = check_spec_approval(
        spec_file,
        lock_path,
        keys_path=keys_path,
        config_hash=config_hash,
        expected_registry_hash=expected_registry_hash,
    )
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

    # 3. Config hash, verifier version & honest status check
    if config_hash and manifest.get("config_hash", "") != config_hash:
        errors.append("Proof artifact config_hash mismatch (re-verification required).")

    if manifest.get("verifier_version") != __version__:
        errors.append(
            f"Proof artifact verifier version mismatch: "
            f"{manifest.get('verifier_version')!r} != {__version__!r}."
        )

    overall_status = manifest.get("overall_status")
    is_proof_checked = overall_status == "ProofChecked" and bool(manifest.get("proof_checked"))
    if require_proof_checked:
        if not is_proof_checked:
            errors.append(
                f"Independent proof certificate validation required (overall_status={overall_status!r}, expected 'ProofChecked')."
            )
    elif overall_status not in ("ProofChecked", "SolverVerified"):
        errors.append(
            f"Proof artifact does not have ProofChecked or SolverVerified status (got {overall_status!r})."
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

    ok = len(errors) == 0
    return ProofValidationResult(
        valid=ok,
        proof_checked=(ok and is_proof_checked),
        authenticated_approval=(ok and approval.authenticated),
        errors=errors,
    )
