# Axiom

[![Axiom CI](https://github.com/jjosh2005/axiom/actions/workflows/ci.yml/badge.svg)](https://github.com/jjosh2005/axiom/actions/workflows/ci.yml)

**A formally verified systems programming language & compiler extension built on [Blood](https://github.com/anomalyco/blood) and Z3, featuring a Specification Integrity System (SIS).**

> **Status:** Early prototype (`v0.2`). Implements separate `.spec.ax` / `.impl.ax` compilation, static type & effect checking, checked `i64` arithmetic VCs, inter-procedural contract composition, Z3 SMT-LIB2 verification, canonical AST Merkle hashing, hashed `axiom.json` configs, formal refinement checking, tamper-evident `.proof.json` manifests, contracted OS/network/thread stdlib bindings, and fail-closed native executable compilation (`blood axiom build`).

---

## Why Axiom?

Ordinary contract verifiers prove that an implementation satisfies its contract ($\text{Impl} \models \text{Spec}$), but cannot stop an author—or an AI coding agent—from silently weakening the specification until it becomes trivial.

Axiom solves this by integrating five correctness dimensions into one compiler pipeline:

1. **Resource safety** — Blood's origin-based ownership, affine/linear types, and GC-free native compilation.
2. **Behavioral correctness** — Formal `requires`, `ensures`, and `modifies` contracts verified with Z3 (including overflow and division-by-zero checks).
3. **Effect containment** — Explicit `needs { Console, Network, FileSystem, Clock, Process, Threading }` double-enforced by Axiom's VIR, `axiom.json` allowlists, and Blood's native capability system.
4. **Specification Integrity System (SIS)** — Separate `.spec.ax` and `.impl.ax` artifacts, canonical AST Merkle SHA-256 hashing, `.sis.lock` approval gates, behavioral refinement checking ($P \Rightarrow P'$, $(P \land Q') \Rightarrow Q$, $E' \subseteq E$, $M' \subseteq M$), and tamper-evident `.proof.json` manifests.
5. **Hashed configuration governance (`axiom.json`)** — Every compiler/policy flag is hashed into `config_hash` and bound into both `.sis.lock` and `.proof.json`. Silently disabling checks (like `check_overflow: false`) immediately invalidates existing approvals and proofs, and disabled checks / OS trust boundaries are honestly recorded in `trusted_assumptions`.

See [docs/AXIOM_SPEC_v0.2.md](docs/AXIOM_SPEC_v0.2.md) for the complete technical specification.

---

## Repository Structure

```text
axiom/
├── docs/
│   └── AXIOM_SPEC_v0.2.md        # Formalized technical specification (v0.2)
├── compiler/
│   └── axiom/                    # Native Blood compiler extension (namespace blood.axiom;)
│       ├── ast.blood             # AST nodes and error types
│       ├── parse.blood           # Lexer & recursive-descent parser for .spec.ax / .impl.ax
│       ├── vir.blood             # Static type checker, effect subtyping, and Typed VIR
│       ├── smt.blood             # Path-sensitive SMT-LIB2 VC gen, call composition, Z3 bridge
│       ├── config.blood          # Hashed axiom.json config, allowlists, trusted_assumptions
│       ├── stdlib.blood          # Contracted Console/Network/FS/Clock/Threading/Process bindings
│       ├── sis.blood             # Merkle hashing, .sis.lock, refinement, .proof.json, CLI
│       ├── codegen.blood         # Fail-closed Axiom -> Blood -> LLVM native executable lowering
│       ├── axiom_tests.blood     # 13 native Blood + Z3 acceptance tests
│       ├── axiom_fuzz_security_tests.blood # 10 property-fuzz, differential soundness & security red-team tests
│       └── axiom_vm_tests.blood  # 4 pure-Blood BIR VM tests (zero Clang required)
├── patches/
│   └── blood-driver.patch        # Wires `blood axiom` into anomalyco/blood's CLI driver
├── scripts/
│   ├── install-blood-axiom.ps1   # One-command Windows installer & builder
│   └── install-blood-axiom.sh    # One-command Linux / macOS installer & builder
├── examples/
│   ├── axiom.json                # Default strict project configuration
│   ├── math.spec.ax              # Pure arithmetic contracts
│   ├── math.impl.ax
│   ├── math_v2_weakened.spec.ax  # Weakened spec demo rejected by `axiom refine`
│   ├── app.spec.ax               # Multi-function verified executable (outputs 31)
│   ├── app.impl.ax
│   ├── net_app.spec.ax           # Verified packet sanitizer + UDP socket + OS thread + console I/O
│   └── net_app.impl.ax
└── prototype-py/                 # Standalone Python + Z3 reference prototype (fast zero-Clang start)
```

---

## Installation

You can install either the **full native Blood+Axiom compiler** (supports `blood axiom build` to native executables) or the **lightweight Python+Z3 prototype** (for quick contract/SIS experimentation without LLVM/Clang).

### Option A: Full Native Blood+Axiom Compiler (Recommended)

#### Prerequisites
- **Git**
- **LLVM / Clang 16+** (`clang` and `lld` / `lld-link`):
  - **Windows:** `winget install -e --id LLVM.LLVM` + Visual Studio 2022 Build Tools (C++ desktop workload + Windows SDK)
  - **macOS:** Xcode Command Line Tools (`xcode-select --install`)
  - **Linux:** `sudo apt install clang lld` (or your distro's Clang 16+ package)
- **Z3 SMT Solver:**
  - Either native `z3` on `PATH` (`winget install Microsoft.Z3` / `brew install z3` / `apt install z3`), **or** Python 3.11+ with `pip install z3-solver` (the installer scripts set up a local `.venv` with `z3-solver` automatically if `z3` is not found).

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

The installer:
1. Clones `anomalyco/blood` into `blood-fork/`.
2. Copies `compiler/axiom/*.blood` into `blood-fork/compiler/axiom/` and applies `patches/blood-driver.patch`.
3. Installs the Blood seed toolchain into `blood-fork/.blood-bin`.
4. Sets up Z3 (uses `z3` on `PATH` if present, otherwise creates `.venv` with `z3-solver`).
5. Builds the self-hosted **`blood-fork/blood-axiom`** (`blood-axiom.exe` on Windows) compiler binary.

#### Manual Build Steps
If you prefer to apply the extension to an existing `anomalyco/blood` checkout yourself:

```bash
# Inside your anomalyco/blood checkout:
cp -r /path/to/axiom/compiler/axiom compiler/axiom
git apply /path/to/axiom/patches/blood-driver.patch

# Typecheck & run tests:
blood check compiler/axiom/
blood test compiler/axiom/axiom_tests.blood

# Build the extended compiler binary:
blood build --dev blood.drive.main -o ./blood-axiom
```

> **Tip (Windows):** If `clang.exe` is not on `PATH`, set `$env:BLOOD_CC = "C:\Program Files\LLVM\bin\clang.exe"`. If using Python's `z3-solver` instead of a standalone `z3` binary, set `$env:AXIOM_Z3_PY = "<path-to-venv>\Scripts\python.exe"`.

---

### Option B: Lightweight Python + Z3 Prototype (Zero Clang Required)

```bash
git clone https://github.com/jjosh2005/axiom.git
cd axiom/prototype-py

python -m venv .venv
# Windows PowerShell:
.\.venv\Scripts\Activate.ps1
# Linux / macOS:
# source .venv/bin/activate

pip install z3-solver

# Run all 12 acceptance tests:
PYTHONPATH=src python -m unittest discover -s tests -v
```

---

## Quickstart

### 1. Initialize a Hashed Project Config (`axiom.json`)
```powershell
.\blood-fork\blood-axiom.exe axiom init-config --config examples\axiom.json
# [CONFIG] wrote examples\axiom.json (config_hash=cbc418bec2913049...)
```

### 2. Approve a Specification (`.spec.ax` $\to$ `.sis.lock`)
```powershell
.\blood-fork\blood-axiom.exe axiom approve examples\net_app.spec.ax `
    --config examples\axiom.json `
    --lock examples\net_app.sis.lock `
    --approver spec-owner
```

### 3. Verify & Compile to a Native Executable (Fail-Closed)
```powershell
.\blood-fork\blood-axiom.exe axiom build examples\net_app.spec.ax examples\net_app.impl.ax `
    --config examples\axiom.json `
    --lock examples\net_app.sis.lock `
    --proof examples\net_app.proof.json `
    -o examples\net_app.exe

# Run the verified native binary:
.\examples\net_app.exe
```
If `.sis.lock` is missing or stale, `axiom.json` was edited, any spec is contradictory, any effect violates `allow_effects`, or any Z3 obligation is `Refuted` or `Unknown`, **`build` aborts and refuses to emit a binary.**

### 4. Independently Validate a Proof Artifact
```powershell
.\blood-fork\blood-axiom.exe axiom check-proof examples\net_app.spec.ax examples\net_app.impl.ax `
    --config examples\axiom.json `
    --lock examples\net_app.sis.lock `
    --proof examples\net_app.proof.json
# [VALID] Proof artifact is authentic, approved, config-matched (...), and up to date.
```
Try editing `examples\axiom.json` (e.g. changing `"check_overflow": true` to `false`) and re-running `check-proof`: SIS immediately rejects it because the `config_hash` no longer matches `.sis.lock` and `.proof.json`.

### 5. Catch Weakened Specifications with `refine`
```powershell
.\blood-fork\blood-axiom.exe axiom refine examples\math.spec.ax examples\math_v2_weakened.spec.ax
# [REFINEMENT OK] increment
# [REFINEMENT REJECTED] abs_val (Refuted):
#   - Postcondition weakened: proposed spec permits outputs forbidden by approved spec.
# [REFINEMENT OK] safe_divide
```

---

## CLI Reference

```text
blood-axiom axiom <subcommand> [args...] [flags]
```

| Subcommand | Description |
|---|---|
| `init-config [--config FILE]` | Generate a default strict `axiom.json` and print its SHA-256 `config_hash`. |
| `approve SPEC.ax --lock LOCK [--config FILE] [--approver NAME]` | Consistency-check `SPEC.ax`, enforce `allow_effects`, and write a `.sis.lock` binding spec Merkle hashes + `config_hash`. |
| `verify SPEC.ax IMPL.ax [--config FILE] [--lock LOCK] [--proof PROOF]` | Type/effect check, verify all VCs via Z3, and emit a bound `.proof.json` manifest. |
| `build SPEC.ax IMPL.ax -o OUT [--config FILE] [--lock LOCK] [--proof PROOF] [--entry FN] [--emit-blood FILE]` | Fail-closed SIS + Z3 verification followed by lowering to Blood/LLVM native executable. |
| `refine OLD.spec.ax NEW.spec.ax` | Verify behavioral refinement: $P \Rightarrow P'$, $(P \land Q') \Rightarrow Q$, $E' \subseteq E$, $M' \subseteq M$. |
| `check-proof SPEC.ax IMPL.ax --lock LOCK --proof PROOF [--config FILE]` | Independently validate proof integrity hash, `config_hash`, lockfile approval, and spec/impl freshness. |

---

## Project Configuration (`axiom.json`)

```json
{
  "verify_libraries": true,
  "require_approval_lock": true,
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

- **`config_hash`:** Canonical SHA-256 over all fields (sorted `allow_effects`, whitespace-independent), stored in `.sis.lock` and `.proof.json`.
- **`allow_effects`:** Project-level capability sandbox. Removing `"Network"` or `"Process"` causes `approve`, `verify`, and `build` to reject any function requesting those effects.
- **Honest downgrade:** Disabling `check_overflow`, `check_consistency`, `require_approval_lock`, or `verify_libraries` adds entries to `trusted_assumptions` in `.proof.json` and downgrades `verification_level` from `"Contracted"` to `"PartialContracted"`.

---

## Contracted Standard Library Bindings

Axiom exposes contracted stdlib functions backed by Blood's native `std.sys.*`. External inputs (stdin, network packets) are modeled as unconstrained symbolic `i64` values in Z3 so callers must prove safety for all possible external inputs, and each called boundary is recorded in `.proof.json` under `trusted_assumptions`:

| Function | Effect (`needs`) | Contract |
|---|---|---|
| `console_print_i64(val: i64) -> i64` | `Console` | `ensures { result == 0 }` |
| `console_read_i64() -> i64` | `Console` | Unconstrained symbolic `i64` |
| `net_udp_bind_check(port: i64) -> i64` | `Network` | `requires { 0 <= port <= 65535 }`, `ensures { result == 0 \|\| result == -1 }` |
| `net_udp_recv_i64(port: i64) -> i64` | `Network` | `requires { 0 < port <= 65535 }`, unconstrained symbolic `i64` |
| `fs_cwd_accessible() -> bool` | `FileSystem` | Checks filesystem accessibility |
| `clock_now_ns() -> i64` | `Clock` | `ensures { result >= 0 }` |
| `thread_spawn_echo(x: i64) -> i64` | `Threading` | Real OS thread spawn + linear `Thread.join`, `ensures { result == x }` |
| `process_env_present() -> bool` | `Process` | Checks host process environment |

---

## Running the Test Suites

```powershell
# 1. Native Blood + live Z3 acceptance tests (13 tests):
cd blood-fork
.\.blood-bin\bin\blood.exe test compiler\axiom\axiom_tests.blood

# 2. Blood property fuzzing, differential soundness & security red-team suite (10 tests):
.\.blood-bin\bin\blood.exe test compiler\axiom\axiom_fuzz_security_tests.blood

# 3. Pure-Blood BIR VM tests (4 tests, no Clang required):
.\.blood-bin\bin\blood.exe test --engine vm compiler\axiom\axiom_vm_tests.blood

# 4. Python + Z3 acceptance & Hypothesis fuzz/security suite (25 tests):
cd ..\prototype-py
$env:PYTHONPATH = "src"
.\.venv\Scripts\python.exe -m unittest discover -s tests -v
```

---

## Current Scope & Roadmap

- **Implemented (`v0.2`):** `i64`/`bool` core language, `let`/`if`/`else`/function calls, inter-procedural contract composition, checked `i64` overflow & division-by-zero VCs, Z3 SMT-LIB2 solver bridge with strict `Verified`/`Refuted`/`Unknown` outcomes, canonical AST Merkle hashing, hashed `axiom.json`, SIS `.sis.lock` / refinement / consistency / `.proof.json`, contracted `std.sys.*` bindings, and `blood axiom build` native compilation.
- **Planned:** Structs & algebraic data types with persistent invariants, `Vec`/slices & `forall` quantifiers, `while` loops + loop invariants, SIS specification mutation testing (`blood axiom mutate`), independent proof-certificate checking (cvc5 Alethe + Carcara), and verified backend lowering for the `End-to-End` tier.

## License

MIT — see [LICENSE](LICENSE). Built on [anomalyco/blood](https://github.com/anomalyco/blood) (MIT).
