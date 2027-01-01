# Axiom

[![Axiom CI](https://github.com/jjosh2005/axiom/actions/workflows/ci.yml/badge.svg)](https://github.com/jjosh2005/axiom/actions/workflows/ci.yml)

**An experimental systems-language compiler extension for contract verification and specification integrity, built on [Blood](https://github.com/anomalyco/blood), Z3, cvc5, and Carcara.**

> **Status:** Experimental research prototype (`v0.4`). Implements separate `.spec.ax` / `.impl.ax` compilation, independent `SymbolId`-based Typed VIR with fail-closed `validate_vir` invariant checking, a machine-checked **Lean 4.37.1** whole-function symbolic-execution & VC soundness proof (`formal/AxiomCore.lean`, all 21 `VirExpr` + 4 `VirStmt` constructors, zero `sorry`s), an automated 3-way Python↔Blood↔Lean constructor drift gate, systematic VIR-to-native translation validation, Z3 + `cvc5` dual-solver verification, independent Alethe proof-certificate checking via **Carcara**, RFC 8032 **Ed25519-signed** `.sis.lock` approvals with `m-of-n` threshold key registries, transactional refinement-gated approvals, hashed `axiom.json` configs, contracted OS/network/thread stdlib bindings, and native compilation via Blood's LLVM backend.

---

## Why Axiom?

Ordinary contract verifiers check that an implementation satisfies its contract ($\text{Impl} \models \text{Spec}$), but cannot stop an author—or an AI coding agent—from silently weakening the specification until it becomes trivial.

Axiom organizes correctness around **four independent trust boundaries**:

| Layer | Trust Boundary | What Axiom `v0.3` Implements |
|---|---|---|
| **Layer 1: Specification Governance** | Who authorized this spec & config? | RFC 8032 **Ed25519** signed `.sis.lock` approvals verified against a separately governed `.sis.keys.json` public-key registry (`m-of-n` threshold reviewers, distinct-signer enforcement) + transactional refinement-gated `approve --prev-spec`. |
| **Layer 2: Specification Integrity (SIS)** | Was the spec weakened or altered? | Separate `.spec.ax` / `.impl.ax` files, canonical alpha-invariant AST Merkle SHA-256 hashing, hashed `axiom.json` configs (`config_hash`), consistency checking, and 5-dimension behavioral refinement checking ($P \Rightarrow P'$, $(P \land Q') \Rightarrow Q$, $E' \subseteq E$, $M' \subseteq M$). |
| **Layer 3: Mathematical Verification** | Does the implementation satisfy the spec? | Checked `i64` arithmetic VCs (`add`/`sub`/`mul`/`div`/`mod` overflow & div-by-zero), strict three-valued outcomes (`Verified`/`Refuted`/`Unknown`), Z3 vs. `cvc5` differential checking, and independent Alethe proof-certificate validation via **Carcara** (`ProofChecked` vs. `SolverVerified`). |
| **Layer 4: Execution Integrity** | Does the compiled binary honor the IR? | Blood's origin-based ownership, explicit `needs { ... }` effect enforcement, contracted `std.sys.*` runtime trust boundaries, and Blood's LLVM backend (**currently a trusted component**, explicitly recorded as `"llvm_backend_unverified"` in `.proof.json`). |

See [docs/AXIOM_SPEC_v0.3.md](docs/AXIOM_SPEC_v0.3.md) for the normative specification (including the AST-to-VC semantics mapping and feature status matrix), [docs/THREAT_MODEL.md](docs/THREAT_MODEL.md) for the explicit TCB & governance trust root, and [CONTRIBUTING.md](CONTRIBUTING.md) for contributor setup.

---

## Security Model & Honest Guarantees

Axiom explicitly separates **artifact integrity**, **governance authentication**, **independent proof checking**, and **verified compilation**:

- **Unsigned vs. Ed25519-authenticated approvals:** A plain SHA-256 hash in `.sis.lock` detects accidental drift, **not** an adversary with write access who regenerates both the spec and lockfile. Cryptographic governance requires enforcing Ed25519 signatures against an out-of-band `.sis.keys.json` trusted-key registry (`--keys` or `"require_signed_approvals": true`). Whenever a lockfile is unsigned, `.proof.json` explicitly records `"governance:unsigned_approval"` in `trusted_assumptions`.
- **`SolverVerified` vs. `ProofChecked`:** A `.proof.json` manifest binds spec, impl, config, and VC provenance hashes, but a Z3-only run is honestly labeled **`SolverVerified`** (with `"smt_solver_unverified_proof"` in `trusted_assumptions`). A manifest earns **`ProofChecked`** *only* when `cvc5` emits an Alethe proof certificate for every obligation and **Carcara** (`carcara check`) independently validates it.
- **Consistency $\neq$ Adequacy:** Axiom checks that preconditions are satisfiable and postconditions are realizable (catching contradictory contracts), but mathematical consistency does not guarantee a contract captures unstated human intent.
- **Unverified LLVM backend:** Source-level proofs establish `Contracted` correctness at the Typed VIR level. Lowering to machine code relies on Blood's compiler and LLVM as trusted components (`"llvm_backend_unverified"` is recorded in build manifests); verified backend lowering is long-term research.

---

## Repository Structure

```text
axiom/
├── docs/
│   ├── AXIOM_SPEC_v0.3.md              # Normative v0.3 specification & AST-to-VC semantics
│   ├── THREAT_MODEL.md                 # Security threat model, key-registry trust root & TCB
│   └── AXIOM_SPEC_v0.2.md              # Historical v0.2 design specification
├── CONTRIBUTING.md                     # Contributor setup, tracks & soundness rules
├── formal/
│   └── AxiomCore.lean                  # Mechanized Lean 4 whole-function symbolic-execution & VC soundness proof
├── conformance/
│   ├── corpus.json                     # Shared Python <-> Blood adversarial structured-stage parity corpus
│   ├── check_parity.py                 # Mandatory CI structured-stage parity & Ed25519 interop gate
│   ├── translation_validate.py         # Systematic multi-program VIR-to-native & runtime-trap validation suite
│   └── check_vir_matrix.py             # Mandatory 3-way Python <-> Blood <-> Lean VIR constructor drift gate
├── compiler/
│   └── axiom/                          # Native Blood compiler extension (namespace blood.axiom;)
│       ├── ast.blood                   # AST nodes and error types
│       ├── parse.blood                 # Lexer & recursive-descent parser for .spec.ax / .impl.ax
│       ├── vir.blood                   # Independent Typed VIR (`VirExpr`/`VirStmt`) with unique `SymbolId`s
│       ├── vir_interp.blood            # Independent executable Typed VIR interpreter
│       ├── smt.blood                   # Disjoint-namespace (`ax_sym_*`/`ax_call_*`) SMT-LIB2 VC gen & Z3 bridge
│       ├── config.blood                # Hashed axiom.json config, allowlists, trusted_assumptions
│       ├── governance.blood            # Pure-Blood RFC 8032 Ed25519 keygen, signing, .sis.keys.json
│       ├── stdlib.blood                # Contracted Console/Network/FS/Clock/Threading/Process bindings
│       ├── sis.blood                   # Merkle hashing, signed .sis.lock, refinement, .proof.json, CLI
│       ├── codegen.blood               # Axiom -> Blood -> LLVM native compilation
│       ├── axiom_tests.blood           # Native Blood + Z3 acceptance & Ed25519 governance suite
│       ├── axiom_fuzz_security_tests.blood # Guarded differential soundness & security red-team suite
│       └── axiom_vm_tests.blood        # Pure-Blood BIR VM & coverage-guided std.Tape parser fuzzer
├── patches/
│   └── blood-driver.patch              # Wires `blood axiom` into anomalyco/blood's CLI driver
├── scripts/
│   ├── install-blood-axiom.ps1         # Pinned Windows installer & builder
│   └── install-blood-axiom.sh          # Pinned Linux / macOS installer & builder
├── examples/
│   ├── axiom.json                      # Default strict project configuration
│   ├── math.spec.ax / math.impl.ax     # Pure arithmetic contracts
│   ├── math_v2_weakened.spec.ax        # Weakened spec demo rejected by `refine` / transactional `approve`
│   ├── app.spec.ax / app.impl.ax       # Multi-function verified executable (outputs 31)
│   └── net_app.spec.ax / net_app.impl.ax # Packet sanitizer + UDP socket + OS thread + console I/O
└── prototype-py/                       # Python reference implementation (Z3, cvc5, Carcara, Ed25519)
```

---

## Installation

Both installer scripts pin the exact tested upstream `anomalyco/blood` commit (`5ce8e6972c17a5113bc293486fed8177785ccb75`) so `patches/blood-driver.patch` applies reproducibly.

### Option A: Full Native Blood+Axiom Compiler

#### Prerequisites
- **Git**
- **LLVM / Clang 16+** (`clang` and `lld` / `lld-link`):
  - **Windows:** `winget install -e --id LLVM.LLVM` + Visual Studio 2022 Build Tools (C++ desktop workload + Windows SDK)
  - **macOS:** Xcode Command Line Tools (`xcode-select --install`)
  - **Linux:** `sudo apt install clang lld`
- **Z3 SMT Solver:**
  - Native `z3` on `PATH` (`winget install Microsoft.Z3` / `brew install z3` / `apt install z3`), **or** Python 3.11+ with `pip install z3-solver` (the installers configure `.venv` automatically if `z3` is missing).

#### Automatic Install — Windows (PowerShell)
```powershell
git clone https://github.com/jjosh2005/axiom.git
cd axiom
powershell -ExecutionPolicy Bypass -File scripts\install-blood-axiom.ps1
```

#### Automatic Install — Linux / macOS
```bash
git clone https://github.com/jjosh2005/axiom.git
cd axiom
bash scripts/install-blood-axiom.sh
```

> **Tip (Windows):** If `clang.exe` is not on `PATH`, set `$env:BLOOD_CC = "C:\Program Files\LLVM\bin\clang.exe"`. If using Python's `z3-solver` instead of standalone `z3`, set `$env:AXIOM_Z3_PY = "<path-to-venv>\Scripts\python.exe"`.

---

### Option B: Python Prototype with cvc5 Alethe + Carcara + Ed25519 (Zero Clang Required)

```bash
git clone https://github.com/jjosh2005/axiom.git
cd axiom/prototype-py

python -m venv .venv
# Windows PowerShell: .\.venv\Scripts\Activate.ps1
# Linux / macOS:      source .venv/bin/activate

pip install z3-solver cvc5 cryptography hypothesis

# Optional (Linux/Cargo): install Carcara for independent Alethe proof checking
# cargo install --locked carcara

PYTHONPATH=src python -m unittest discover -s tests -v
```

---

## Quickstart (Authenticated v0.3 Workflow)

### 1. Initialize Hashed Config & Generate an Ed25519 Reviewer Key
```bash
./blood-fork/blood-axiom axiom init-config --config examples/axiom.json
./blood-fork/blood-axiom axiom keygen --id alice --out-key /tmp/alice.ed25519.key --keys examples/.sis.keys.json --min-approvals 1
```
*(Keep `alice.ed25519.key` private and outside Git; commit `.sis.keys.json` under protected branch rules.)*

### 2. Sign an Approved Specification (with Mandatory Key-Registry Binding & Optional Transactional Refinement Gate)
```bash
./blood-fork/blood-axiom axiom approve examples/net_app.spec.ax \
    --config examples/axiom.json \
    --lock examples/net_app.sis.lock \
    --key /tmp/alice.ed25519.key \
    --key-id alice \
    --keys examples/.sis.keys.json
```
When updating an existing spec, pass `--prev-spec OLD.spec.ax` to automatically reject weakened contracts unless `--allow-breaking` is explicitly signed. For `m-of-n` team approvals, a second reviewer runs `approve` with `--co-sign`.

### 3. Verify & Compile to a Native Executable (with Pinned Trust Root)
```bash
./blood-fork/blood-axiom axiom build examples/net_app.spec.ax examples/net_app.impl.ax \
    --config examples/axiom.json \
    --lock examples/net_app.sis.lock \
    --keys examples/.sis.keys.json \
    --expected-registry-hash "<registry_hash printed by keygen>" \
    --proof examples/net_app.proof.json \
    -o /tmp/net_app

/tmp/net_app
```

### 4. Validate Manifest Integrity, Ed25519 Signatures & Config Freshness
```bash
./blood-fork/blood-axiom axiom check-proof examples/net_app.spec.ax examples/net_app.impl.ax \
    --config examples/axiom.json \
    --lock examples/net_app.sis.lock \
    --keys examples/.sis.keys.json \
    --proof examples/net_app.proof.json
```

### 5. Independently Check Alethe Proof Certificates with Carcara (Python CLI)
```bash
PYTHONPATH=prototype-py/src python -m axiom verify examples/math.spec.ax examples/math.impl.ax \
    --lock /tmp/math.sis.lock --keys /tmp/.sis.keys.json \
    --proof /tmp/math.proof.json --certify

PYTHONPATH=prototype-py/src python -m axiom check-proof examples/math.spec.ax examples/math.impl.ax \
    --lock /tmp/math.sis.lock --keys /tmp/.sis.keys.json \
    --proof /tmp/math.proof.json --require-proof-checked
```

---

## CLI Reference

| Subcommand | Description |
|---|---|
| `init-config [--config FILE]` | Generate a default `axiom.json` and print its SHA-256 `config_hash`. |
| `keygen --id ID --out-key PRIV [--keys REG] [--min-approvals N]` | Generate an OS-entropy Ed25519 keypair and register the public key in `.sis.keys.json`. |
| `approve SPEC.ax --lock LOCK [--key PRIV --key-id ID] [--prev-spec OLD] [--co-sign] [--allow-breaking]` | Consistency-check `SPEC.ax`, enforce transactional refinement against `OLD`, and write/co-sign `.sis.lock`. |
| `verify SPEC.ax IMPL.ax [--lock LOCK] [--keys REG] [--proof PROOF] [--certify]` | Check approval/signatures, verify VCs, optionally certify via `cvc5` + Carcara, and emit `.proof.json`. |
| `build SPEC.ax IMPL.ax -o OUT [--config FILE] [--lock LOCK] [--keys REG] [--proof PROOF]` | Gate native Blood/LLVM lowering behind SIS + Z3 verification; records `llvm_backend_unverified`. |
| `refine OLD.spec.ax NEW.spec.ax` | Verify 5-dimension behavioral refinement (`signature`, `precondition`, `postcondition`, `effects`, `frame`). |
| `check-proof SPEC.ax IMPL.ax --lock LOCK --proof PROOF [--keys REG] [--require-proof-checked]` | Validate manifest hash, Ed25519 signatures, `config_hash`, spec/impl freshness, and optional `ProofChecked` status. |

---

## Project Configuration (`axiom.json`)

```json
{
  "verify_libraries": true,
  "require_approval_lock": true,
  "require_signed_approvals": false,
  "check_consistency": true,
  "check_overflow": true,
  "solver_timeout_ms": 5000,
  "allow_effects": [
    "Console",
    "FileSystem",
    "Network",
    "Clock",
    "Random",
    "Process",
    "Threading"
  ],
  "allow_stdlib_trust_boundaries": true
}
```

Set `"require_signed_approvals": true` to make Ed25519 signature verification against `--keys` mandatory on every `verify`, `build`, and `check-proof`.

---

## Supported Operating Systems & Troubleshooting

| Platform | Blood+Axiom Native Compiler | Python Prototype (`Z3` + `cvc5` + `Ed25519`) | Carcara 1.2.0 (`ProofChecked`) |
|---|---|---|---|
| **Linux (x86-64)** | Native (tested in CI on `ubuntu-latest`) | Native | Pre-built Linux release binary (`carcara-linux`, SHA-256 verified in CI) |
| **Windows 10/11** | Native PowerShell (`clang` + VS Build Tools) or WSL2 | Native PowerShell or WSL2 | Via `cargo install --locked carcara` or WSL2 |
| **macOS** | Native (`xcode-select --install` + `z3`) | Native | Via `cargo install --locked carcara` |

### Common Troubleshooting
- **`clang.exe` not found (Windows):** Install LLVM (`winget install -e --id LLVM.LLVM`) + Visual Studio Build Tools (C++ workload & Windows SDK), then set `$env:BLOOD_CC = "C:\Program Files\LLVM\bin\clang.exe"`. To run pure Blood VM tests without Clang, pass `--engine vm`.
- **`z3` not found on `PATH`:** Either install native `z3` (`apt install z3` / `brew install z3` / `winget install Microsoft.Z3`) or point Blood at a Python venv with `z3-solver` via `AXIOM_Z3_PY=/path/to/python`.
- **`carcara` binary not found (`--certify`):** Download `carcara-linux` from `ufmg-smite/carcara` releases (Linux) or run `cargo install --locked carcara`, then ensure `carcara` is on `PATH` or set `AXIOM_CARCARA=/path/to/carcara`.
- **`cvc5` import error:** Install `pip install cvc5 cryptography z3-solver` inside your active Python 3.11+ virtualenv.

---

## Running the Test Suites & Audits

All suites are executed continuously in [GitHub Actions CI](.github/workflows/ci.yml):

```bash
# Blood compiler extension (typecheck, zero-warning lint, VM, guarded native Z3, 10s coverage fuzzer):
cd blood-fork
blood check compiler/axiom/
blood lint compiler/axiom/
blood test --engine vm compiler/axiom/axiom_vm_tests.blood
blood test --guard compiler/axiom/axiom_tests.blood
blood test --guard compiler/axiom/axiom_fuzz_security_tests.blood
blood test --engine vm --fuzz 10s -k "random token soup" compiler/axiom/axiom_vm_tests.blood

# Python prototype (mypy --strict, ruff, bandit, pip-audit, acceptance + Hypothesis + cvc5/Carcara + Ed25519):
cd ../prototype-py
mypy --strict --ignore-missing-imports src
ruff check --select E,F,W,B,S,C4,SIM,RET,UP,ARG,RUF --ignore E501 src
bandit -r src -l
PYTHONPATH=src python -m unittest discover -s tests -v
```

*(Exact test counts are reported live by each test runner in CI rather than hard-coded across prose sections.)*

---

## Roadmap

- **Implemented (`v0.3`):** `i64`/`bool` core language, `let`/`if`/`else`/function calls, inter-procedural contract composition, checked `i64` arithmetic VCs (including `I64_MIN / -1` and `I64_MIN % -1`), Z3 + `cvc5` dual-solver verification, Carcara Alethe independent proof checking (`ProofChecked` vs. `SolverVerified`), RFC 8032 Ed25519 signed `.sis.lock` approvals with `m-of-n` key registries, transactional refinement-gated approvals, 5-dimension `RefinementResult`, hashed `axiom.json`, contracted `std.sys.*` bindings, and pinned Blood/LLVM compilation.
- **Planned:** Structs & algebraic data types with persistent invariants and path-sensitive heap framing (`modifies { account.balance }`), `Vec`/slices & `forall` quantifiers, `while` loops + loop invariants, SIS specification mutation testing (`blood axiom mutate`), native Blood Carcara bridge, and verified backend lowering.

## License

MIT — see [LICENSE](LICENSE). Built on [anomalyco/blood](https://github.com/anomalyco/blood) (MIT).
