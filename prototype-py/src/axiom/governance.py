"""Layer 1: Cryptographic Specification Governance (RFC 8032 Ed25519 key registries,
anti-replay project/policy binding, key revocation, and m-of-n threshold signatures).
"""

from __future__ import annotations

import hashlib
import json
import os
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import (
    Ed25519PrivateKey,
    Ed25519PublicKey,
)


class GovernanceError(Exception):
    """Raised when cryptographic specification governance or refinement gating fails."""


@dataclass(frozen=True)
class AuthorizedKey:
    key_id: str
    public_key_hex: str
    role: str = "spec-owner"


@dataclass(frozen=True)
class KeyRegistry:
    format_version: str
    min_approvals: int
    authorized_keys: dict[str, AuthorizedKey]
    project_id: str = "default"
    policy_version: int = 1
    revoked_keys: frozenset[str] = frozenset()


def registry_canonical_hash(registry: KeyRegistry) -> str:
    """Computes a canonical SHA-256 hash of a trusted key registry (trust-root fingerprint)."""
    keys_part = ",".join(
        f"{k.key_id}:{k.public_key_hex}:{k.role}"
        for _, k in sorted(registry.authorized_keys.items())
    )
    revoked_part = ",".join(sorted(registry.revoked_keys))
    canonical = (
        f"v={registry.format_version}|proj={registry.project_id}|pol={registry.policy_version}"
        f"|min={registry.min_approvals}|keys={keys_part}|revoked={revoked_part}"
    )
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def canonical_approval_payload(
    fn_name: str,
    version: str,
    spec_merkle_hash: str,
    config_hash: str,
    key_id: str,
    *,
    breaking_change: bool = False,
    project_id: str = "default",
    policy_version: int = 1,
    registry_hash: str = "",
) -> bytes:
    """Domain-separated deterministic byte payload signed by Ed25519 (shared with Blood).

    Binds approvals to project identity (`project_id`), governance `policy_version`,
    and trusted key `registry_hash` to prevent cross-project, cross-policy, and
    registry-substitution attacks.
    """
    brk = "true" if breaking_change else "false"
    msg = (
        f"axiom-sis-v0.3|proj={project_id}|pol={policy_version}|reg={registry_hash}"
        f"|fn={fn_name}|ver={version}|spec={spec_merkle_hash}"
        f"|cfg={config_hash}|key={key_id}|breaking={brk}"
    )
    return msg.encode("utf-8")


def _parse_hex_bytes(hex_str: str, expected_len: int, label: str) -> bytes:
    cleaned = hex_str.strip().lower()
    if len(cleaned) != expected_len * 2:
        raise GovernanceError(
            f"Invalid {label}: expected {expected_len * 2} hex chars, got {len(cleaned)}."
        )
    try:
        raw = bytes.fromhex(cleaned)
    except ValueError as exc:
        raise GovernanceError(f"Invalid hex in {label}: {exc}") from exc
    return raw


def generate_ed25519_keypair(
    key_id: str,
    priv_key_path: Path,
    *,
    registry_path: Path | None = None,
    role: str = "spec-owner",
    min_approvals: int = 1,
    project_id: str = "default",
    policy_version: int = 1,
) -> tuple[str, str]:
    """Generates an Ed25519 seed + public key, saves the private seed, and optionally updates .sis.keys.json.

    Returns `(seed_hex, public_key_hex)`.
    """
    if not key_id or "|" in key_id:
        raise GovernanceError(f"Invalid key_id: {key_id!r}")
    if min_approvals < 1:
        raise GovernanceError("min_approvals must be >= 1")
    if policy_version < 1:
        raise GovernanceError("policy_version must be >= 1")
    if not project_id or "|" in project_id:
        raise GovernanceError(f"Invalid project_id: {project_id!r}")

    priv = Ed25519PrivateKey.generate()
    seed_bytes = priv.private_bytes_raw()
    pub_bytes = priv.public_key().public_bytes_raw()
    seed_hex = seed_bytes.hex()
    pub_hex = pub_bytes.hex()

    priv_key_path.parent.mkdir(parents=True, exist_ok=True)
    priv_key_path.write_text(seed_hex + "\n", encoding="utf-8")
    if os.name != "nt":
        priv_key_path.chmod(0o600)

    if registry_path is not None:
        register_public_key(
            registry_path,
            key_id=key_id,
            public_key_hex=pub_hex,
            role=role,
            min_approvals=min_approvals,
            project_id=project_id,
            policy_version=policy_version,
        )

    return seed_hex, pub_hex


def register_public_key(
    registry_path: Path,
    *,
    key_id: str,
    public_key_hex: str,
    role: str = "spec-owner",
    min_approvals: int | None = None,
    project_id: str | None = None,
    policy_version: int | None = None,
) -> dict[str, Any]:
    """Adds or updates an authorized public key in a `.sis.keys.json` registry."""
    _parse_hex_bytes(public_key_hex, 32, "public_key_hex")
    if registry_path.exists():
        data: dict[str, Any] = json.loads(registry_path.read_text(encoding="utf-8"))
    else:
        data = {
            "format_version": "0.3",
            "project_id": project_id or "default",
            "policy_version": policy_version if policy_version is not None else 1,
            "min_approvals": min_approvals if min_approvals is not None else 1,
            "authorized_keys": [],
            "revoked_keys": [],
        }

    if min_approvals is not None:
        if min_approvals < 1:
            raise GovernanceError("min_approvals must be >= 1")
        data["min_approvals"] = min_approvals
    if project_id is not None:
        if not project_id or "|" in project_id:
            raise GovernanceError(f"Invalid project_id: {project_id!r}")
        data["project_id"] = project_id
    if policy_version is not None:
        if policy_version < 1:
            raise GovernanceError("policy_version must be >= 1")
        data["policy_version"] = policy_version

    keys_list: list[dict[str, str]] = [
        k for k in data.get("authorized_keys", []) if k.get("key_id") != key_id
    ]
    keys_list.append(
        {
            "key_id": key_id,
            "public_key_hex": public_key_hex.strip().lower(),
            "role": role,
        }
    )
    data["authorized_keys"] = sorted(keys_list, key=lambda item: item["key_id"])
    data["revoked_keys"] = sorted(set(data.get("revoked_keys", [])))
    data["format_version"] = "0.3"

    registry_path.parent.mkdir(parents=True, exist_ok=True)
    registry_path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    return data


def revoke_key(
    registry_path: Path,
    *,
    key_id: str,
    bump_policy_version: bool = False,
) -> dict[str, Any]:
    """Revokes `key_id` in `.sis.keys.json` so signatures from it are immediately rejected."""
    if not registry_path.exists():
        raise GovernanceError(f"Trusted key registry not found: {registry_path}")
    data: dict[str, Any] = json.loads(registry_path.read_text(encoding="utf-8"))
    revoked = set(data.get("revoked_keys", []))
    revoked.add(key_id)
    data["revoked_keys"] = sorted(revoked)
    if bump_policy_version:
        data["policy_version"] = int(data.get("policy_version", 1)) + 1
    registry_path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    return data


def load_key_registry(registry_path: Path) -> KeyRegistry:
    """Loads and validates a `.sis.keys.json` trusted public-key registry."""
    if not registry_path.exists():
        raise GovernanceError(f"Trusted key registry not found: {registry_path}")
    data = json.loads(registry_path.read_text(encoding="utf-8"))
    min_app = int(data.get("min_approvals", 1))
    if min_app < 1:
        raise GovernanceError(f"Invalid min_approvals in {registry_path}: {min_app}")
    project_id = str(data.get("project_id", "default"))
    if not project_id or "|" in project_id:
        raise GovernanceError(f"Invalid project_id in {registry_path}: {project_id!r}")
    policy_version = int(data.get("policy_version", 1))
    if policy_version < 1:
        raise GovernanceError(f"Invalid policy_version in {registry_path}: {policy_version}")

    auth: dict[str, AuthorizedKey] = {}
    for item in data.get("authorized_keys", []):
        kid = str(item.get("key_id", ""))
        pub_hex = str(item.get("public_key_hex", "")).strip().lower()
        role = str(item.get("role", "spec-owner"))
        if not kid:
            raise GovernanceError("Authorized key entry missing key_id.")
        _parse_hex_bytes(pub_hex, 32, f"public_key_hex for {kid!r}")
        auth[kid] = AuthorizedKey(key_id=kid, public_key_hex=pub_hex, role=role)
    if not auth:
        raise GovernanceError(f"Trusted key registry has no authorized keys: {registry_path}")
    revoked = frozenset(str(k) for k in data.get("revoked_keys", []))
    return KeyRegistry(
        format_version=str(data.get("format_version", "0.3")),
        min_approvals=min_app,
        authorized_keys=auth,
        project_id=project_id,
        policy_version=policy_version,
        revoked_keys=revoked,
    )


def sign_approval_entry(
    seed_hex: str,
    *,
    fn_name: str,
    version: str,
    spec_merkle_hash: str,
    config_hash: str,
    key_id: str,
    breaking_change: bool = False,
    project_id: str = "default",
    policy_version: int = 1,
    registry_hash: str = "",
) -> str:
    """Signs a canonical approval payload with an Ed25519 private seed, returning 128 hex chars."""
    seed_bytes = _parse_hex_bytes(seed_hex, 32, "Ed25519 private seed")
    priv = Ed25519PrivateKey.from_private_bytes(seed_bytes)
    payload = canonical_approval_payload(
        fn_name,
        version,
        spec_merkle_hash,
        config_hash,
        key_id,
        breaking_change=breaking_change,
        project_id=project_id,
        policy_version=policy_version,
        registry_hash=registry_hash,
    )
    return priv.sign(payload).hex()


def verify_approval_signature(
    public_key_hex: str,
    signature_hex: str,
    *,
    fn_name: str,
    version: str,
    spec_merkle_hash: str,
    config_hash: str,
    key_id: str,
    breaking_change: bool = False,
    project_id: str = "default",
    policy_version: int = 1,
    registry_hash: str = "",
) -> bool:
    """Verifies an Ed25519 signature over a canonical approval payload."""
    try:
        pub_bytes = _parse_hex_bytes(public_key_hex, 32, "public_key_hex")
        sig_bytes = _parse_hex_bytes(signature_hex, 64, "signature_hex")
        pub = Ed25519PublicKey.from_public_bytes(pub_bytes)
    except (GovernanceError, ValueError):
        return False

    payload = canonical_approval_payload(
        fn_name,
        version,
        spec_merkle_hash,
        config_hash,
        key_id,
        breaking_change=breaking_change,
        project_id=project_id,
        policy_version=policy_version,
        registry_hash=registry_hash,
    )
    try:
        pub.verify(sig_bytes, payload)
        return True
    except InvalidSignature:
        return False
