# Contributing to Axiom

Thank you for your interest in Axiom! Because Axiom is an experimental formal-verification compiler extension, **soundness and honest trust boundaries come before feature velocity**.

## Contribution Tracks

To make issues and PRs easy to review, work is organized into four tracks:
1. **Formal Methods & Semantics** — VC generation, reference operational semantics (`prototype-py/src/axiom/semantics.py`), Carcara/Alethe proofs, refinement calculus, loop invariants / termination measures.
2. **Blood Compiler Integration** — Native Blood modules in `compiler/axiom/`, `patches/blood-driver.patch`, stdlib bindings, LLVM codegen.
3. **Governance & Security** — Ed25519 key registry policies, replay/revocation hardening, fuzzing, threat model.
4. **Documentation & Developer Experience** — Normative specification (`docs/AXIOM_SPEC_v0.3.md`), examples, installers, troubleshooting.

---

## Local Setup & Required Checks Before Opening a PR

### Python Reference Verifier, Differential Semantics & Carcara (`prototype-py/`)
```bash
cd prototype-py
python -m venv .venv
# Linux/macOS: source .venv/bin/activate
# Windows PS:  .\.venv\Scripts\Activate.ps1

pip install --upgrade pip z3-solver cvc5 cryptography hypothesis mypy ruff bandit pip-audit

# Static & security gates (all must pass with 0 findings):
mypy --strict --ignore-missing-imports src
ruff check --select E,F,W,B,S,C4,SIM,RET,UP,ARG,RUF --ignore E501 src
bandit -r src -l
pip-audit --desc off

# Full test suite (acceptance, Hypothesis fuzz/security, cvc5 differential, Ed25519 governance, reference semantics):
PYTHONPATH=src python -m unittest discover -s tests -v
```

### Native Blood Compiler Extension (`compiler/axiom/`)
```bash
# Install pinned anomalyco/blood + apply Axiom extension:
bash scripts/install-blood-axiom.sh            # Linux / macOS
# powershell -ExecutionPolicy Bypass -File scripts\install-blood-axiom.ps1   # Windows

cd blood-fork
blood check compiler/axiom/
blood lint compiler/axiom/                     # Must exit 0 (zero warnings)
blood test --engine vm compiler/axiom/axiom_vm_tests.blood
blood test --guard compiler/axiom/axiom_tests.blood
blood test --guard compiler/axiom/axiom_fuzz_security_tests.blood
blood test --engine vm --fuzz 10s -k "random token soup" compiler/axiom/axiom_vm_tests.blood
```

---

## Rules for Semantic & Soundness Changes

1. **Parity between Blood & Python:** Any change to AST semantics, VC generation, refinement rules, or Ed25519 governance payload format must be implemented and tested in **both** `compiler/axiom/` and `prototype-py/src/axiom/`.
2. **Update the Reference Semantics:** Any new language construct or VC rule must update `prototype-py/src/axiom/semantics.py`, `prototype-py/tests/test_reference_semantics.py`, and Section 3 of `docs/AXIOM_SPEC_v0.3.md`.
3. **Never weaken trust labels:** Never promote `Unknown` to `Verified`, never label Z3-only runs as `ProofChecked`, and never drop `trusted_assumptions` without closing the underlying trust boundary.
4. **Zero-warning Blood discipline:** Keep `pub`/`priv` visibility explicit, avoid `unsafe`, avoid catch-all silent catches, and keep `blood lint compiler/axiom/` at 0 findings.
5. **Pin external dependencies:** Any change to `patches/blood-driver.patch` or upstream Blood version must update the pinned `BLOOD_COMMIT` SHA across both installers, `.github/workflows/ci.yml`, and `docs/AXIOM_SPEC_v0.3.md`.
