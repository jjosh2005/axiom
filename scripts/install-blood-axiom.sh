#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TARGET_DIR="${1:-$REPO_ROOT/blood-fork}"
BLOOD_COMMIT="5ce8e6972c17a5113bc293486fed8177785ccb75"

echo "==> 1. Preparing pinned Blood compiler checkout ($BLOOD_COMMIT) at $TARGET_DIR"
if [ ! -d "$TARGET_DIR" ]; then
  git init "$TARGET_DIR"
  git -C "$TARGET_DIR" remote add origin https://github.com/anomalyco/blood.git
  git -C "$TARGET_DIR" fetch --depth 1 origin "$BLOOD_COMMIT"
  git -C "$TARGET_DIR" checkout FETCH_HEAD
fi

echo "==> 2. Installing Axiom compiler module (compiler/axiom/)"
mkdir -p "$TARGET_DIR/compiler/axiom"
cp "$REPO_ROOT"/compiler/axiom/*.blood "$TARGET_DIR/compiler/axiom/"

echo "==> 3. Applying Blood CLI driver patch (blood axiom)"
(
  cd "$TARGET_DIR"
  if git apply --check "$REPO_ROOT/patches/blood-driver.patch" 2>/dev/null; then
    git apply "$REPO_ROOT/patches/blood-driver.patch"
    echo "    Applied patches/blood-driver.patch"
  else
    echo "    Patch already applied (or workspace modified); skipping."
  fi
)

echo "==> 4. Checking Blood compiler toolchain"
if [ -x "$HOME/.blood/bin/blood" ]; then
  export PATH="$HOME/.blood/bin:$PATH"
fi
if ! command -v blood >/dev/null 2>&1; then
  echo "    Installing Blood toolchain via official installer..."
  curl -fsSL https://blood-lang.org/install.sh | sh
  export PATH="$HOME/.blood/bin:$PATH"
fi

echo "==> 5. Checking Z3 SMT solver"
if command -v z3 >/dev/null 2>&1; then
  echo "    Found z3: $(command -v z3)"
else
  echo "    z3 not found on PATH; setting up .venv with z3-solver..."
  python3 -m venv "$REPO_ROOT/.venv"
  "$REPO_ROOT/.venv/bin/pip" install z3-solver
  export AXIOM_Z3_PY="$REPO_ROOT/.venv/bin/python"
  echo "    Set AXIOM_Z3_PY=$AXIOM_Z3_PY before running blood-axiom."
fi

echo "==> 6. Building blood-axiom"
(
  cd "$TARGET_DIR"
  blood --db ./.blood-db-ax build --dev blood.drive.main -o ./blood-axiom
)

echo ""
echo "Done! Built: $TARGET_DIR/blood-axiom"
