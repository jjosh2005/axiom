"""Layer 3: Independent Alethe proof-certificate generation (cvc5) and Carcara verification."""

from __future__ import annotations

import hashlib
import os
import shutil
import subprocess  # nosec B404
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

from .vcgen import FunctionVerifyResult, VerifyStatus


@dataclass
class ObligationCertResult:
    label: str
    cvc5_status: str
    alethe_sha256: str = ""
    carcara_valid: bool = False
    detail: str = ""


@dataclass
class ProofCertificationResult:
    proof_checked: bool
    checker_version: str = ""
    obligations: list[ObligationCertResult] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)


def resolve_carcara_binary(explicit: str | None = None) -> Path | None:
    """Locates the external Carcara proof-checker binary if available."""
    candidate = explicit or os.environ.get("AXIOM_CARCARA")
    if candidate:
        p = Path(candidate).resolve()
        if p.is_file():
            return p
        return None
    found = shutil.which("carcara")
    if found:
        return Path(found).resolve()
    return None


def generate_alethe_proof(smt2: str, *, tlimit_ms: int = 5000) -> tuple[str, str]:
    """Independently solves an SMT-LIB2 2.6 VC using cvc5 and returns `(status, alethe_proof)`."""
    import cvc5

    tm = cvc5.TermManager()
    solver = cvc5.Solver(tm)
    solver.setOption("produce-proofs", "true")
    solver.setOption("proof-format-mode", "alethe")
    solver.setOption("proof-granularity", "dsl-rewrite")
    solver.setOption("proof-alethe-res-pivots", "true")
    solver.setOption("tlimit-per", str(tlimit_ms))
    if "(set-logic " not in smt2:
        solver.setLogic("ALL")

    parser = cvc5.InputParser(solver)
    sm = parser.getSymbolManager()
    parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, smt2, "axiom_vc.smt2")

    last_status = "unknown"
    while True:
        cmd = parser.nextCommand()
        if cmd.isNull():
            break
        out = cmd.invoke(solver, sm)
        if out:
            token = out.strip().splitlines()[-1].strip()
            if token in ("unsat", "sat", "unknown"):
                last_status = token

    alethe_proof = ""
    if last_status == "unsat":
        proofs = solver.getProof()
        if proofs:
            raw = solver.proofToString(proofs[0])
            alethe_proof = raw.decode("utf-8") if isinstance(raw, bytes) else str(raw)

    return last_status, alethe_proof


def default_rare_file() -> Path:
    """Returns the bundled audited RARE rewrite definitions for Carcara."""
    return Path(__file__).resolve().parent / "data" / "axiom_core.rare"


def check_alethe_with_carcara(
    smt2: str,
    alethe_proof: str,
    *,
    carcara_bin: Path,
    rare_file: Path | None = None,
    timeout_s: int = 30,
) -> tuple[bool, str]:
    """Independently checks an Alethe proof certificate against its SMT-LIB2 problem using Carcara."""
    rare = rare_file if rare_file is not None else default_rare_file()
    with tempfile.TemporaryDirectory(prefix="axiom_carcara_") as tmpdir:
        tmp = Path(tmpdir)
        prob_path = tmp / "problem.smt2"
        proof_path = tmp / "proof.alethe"
        prob_path.write_text(smt2, encoding="utf-8")
        proof_path.write_text(alethe_proof, encoding="utf-8")

        cmd = [str(carcara_bin), "check", str(proof_path), str(prob_path)]
        if rare.is_file():
            cmd.extend(["--rare-file", str(rare)])

        proc = subprocess.run(  # noqa: S603  # nosec B603
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        lower = combined.lower()
        if proc.returncode == 0 and "valid" in lower and "invalid" not in lower and "holey" not in lower:
            return True, combined
        return False, combined or f"carcara exited with code {proc.returncode}"


def certify_verify_results(
    verify_results: list[FunctionVerifyResult],
    *,
    carcara_bin: str | None = None,
    tlimit_ms: int = 5000,
) -> ProofCertificationResult:
    """Generates Alethe certificates via cvc5 and checks every obligation independently with Carcara."""
    resolved = resolve_carcara_binary(carcara_bin)
    if resolved is None:
        return ProofCertificationResult(
            proof_checked=False,
            errors=["Carcara proof checker binary not found (install carcara or set AXIOM_CARCARA)."],
        )

    ver_proc = subprocess.run(  # noqa: S603  # nosec B603
        [str(resolved), "--version"],
        capture_output=True,
        text=True,
        timeout=10,
        check=False,
    )
    checker_ver = (ver_proc.stdout or ver_proc.stderr).strip() or "carcara"

    cert_obs: list[ObligationCertResult] = []
    errors: list[str] = []

    for vr in verify_results:
        if vr.status != VerifyStatus.VERIFIED:
            errors.append(f"Function {vr.name!r} is not solver-verified (status={vr.status.value}).")
            continue
        for ob in vr.obligations:
            label = f"{vr.name}/{ob.label}"
            if ob.status != VerifyStatus.VERIFIED:
                errors.append(f"Obligation {label} is not verified ({ob.status.value}).")
                continue
            cvc5_status, alethe = generate_alethe_proof(ob.smt2, tlimit_ms=tlimit_ms)
            if cvc5_status != "unsat" or not alethe:
                errors.append(
                    f"cvc5 failed to emit Alethe proof for {label} (status={cvc5_status})."
                )
                cert_obs.append(
                    ObligationCertResult(
                        label=label,
                        cvc5_status=cvc5_status,
                        carcara_valid=False,
                        detail=f"cvc5 status={cvc5_status}",
                    )
                )
                continue
            alethe_hash = hashlib.sha256(alethe.encode("utf-8")).hexdigest()
            valid, detail = check_alethe_with_carcara(ob.smt2, alethe, carcara_bin=resolved)
            cert_obs.append(
                ObligationCertResult(
                    label=label,
                    cvc5_status=cvc5_status,
                    alethe_sha256=alethe_hash,
                    carcara_valid=valid,
                    detail=detail,
                )
            )
            if not valid:
                errors.append(f"Carcara rejected Alethe proof for {label}: {detail}")

    return ProofCertificationResult(
        proof_checked=(len(errors) == 0 and len(cert_obs) > 0),
        checker_version=checker_ver,
        obligations=cert_obs,
        errors=errors,
    )
