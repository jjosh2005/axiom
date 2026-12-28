#Requires -Version 5.1
<#
.SYNOPSIS
    Installs and builds the Blood+Axiom native compiler (`blood-axiom.exe`) on Windows.
.DESCRIPTION
    1. Fetches the pinned anomalyco/blood commit into .\blood-fork (if not already present)
    2. Copies compiler\axiom\*.blood into blood-fork\compiler\axiom\
    3. Applies patches\blood-driver.patch to wire `blood axiom` into Blood's driver
    4. Installs the Blood seed toolchain into blood-fork\.blood-bin
    5. Sets up a local Python .venv with z3-solver if `z3` is not already on PATH
    6. Builds blood-fork\blood-axiom.exe
#>
[CmdletBinding()]
param(
    [string]$BloodDir = "blood-fork",
    [switch]$SkipBuild
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

$BloodCommit = "5ce8e6972c17a5113bc293486fed8177785ccb75"
$RepoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path
$TargetDir = Join-Path $RepoRoot $BloodDir

Write-Host "==> 1. Preparing pinned Blood compiler checkout ($BloodCommit) at $TargetDir" -ForegroundColor Cyan
if (-not (Test-Path $TargetDir)) {
    git init $TargetDir
    git -C $TargetDir config core.autocrlf false
    git -C $TargetDir config core.eol lf
    git -C $TargetDir config core.symlinks false
    git -C $TargetDir remote add origin https://github.com/anomalyco/blood.git
    git -C $TargetDir fetch --depth 1 origin $BloodCommit
    git -C $TargetDir checkout FETCH_HEAD
}

Write-Host "==> 2. Installing Axiom compiler module (compiler/axiom/)" -ForegroundColor Cyan
$AxiomDest = Join-Path $TargetDir "compiler\axiom"
New-Item -ItemType Directory -Force -Path $AxiomDest | Out-Null
Copy-Item (Join-Path $RepoRoot "compiler\axiom\*.blood") $AxiomDest -Force

Write-Host "==> 3. Applying Blood CLI driver patch (blood axiom)" -ForegroundColor Cyan
Push-Location $TargetDir
try {
    $patchFile = Join-Path $RepoRoot "patches\blood-driver.patch"
    git apply --check $patchFile 2>$null
    if ($LASTEXITCODE -eq 0) {
        git apply $patchFile
        Write-Host "    Applied patches\blood-driver.patch" -ForegroundColor Green
    } else {
        Write-Host "    Patch already applied (or workspace modified); skipping git apply." -ForegroundColor Yellow
    }
} finally {
    Pop-Location
}

Write-Host "==> 4. Installing Blood seed toolchain" -ForegroundColor Cyan
$BloodBinRoot = Join-Path $TargetDir ".blood-bin"
$BloodExe = Join-Path $BloodBinRoot "bin\blood.exe"
if (-not (Test-Path $BloodExe)) {
    $installer = Join-Path $TargetDir "tools\install\install.ps1"
    powershell -ExecutionPolicy Bypass -File $installer -Version latest -InstallRoot $BloodBinRoot -NoPathUpdate
}

Write-Host "==> 5. Checking Z3 SMT solver" -ForegroundColor Cyan
$z3Cmd = Get-Command z3 -ErrorAction SilentlyContinue
$VenvPy = Join-Path $RepoRoot ".venv\Scripts\python.exe"
if ($z3Cmd) {
    Write-Host "    Found z3 on PATH: $($z3Cmd.Source)" -ForegroundColor Green
} else {
    if (-not (Test-Path $VenvPy)) {
        Write-Host "    z3 not found on PATH; creating .venv with z3-solver..." -ForegroundColor Yellow
        python -m venv (Join-Path $RepoRoot ".venv")
        & (Join-Path $RepoRoot ".venv\Scripts\pip.exe") install z3-solver
    }
    $env:AXIOM_Z3_PY = $VenvPy
    Write-Host "    Configured AXIOM_Z3_PY=$VenvPy" -ForegroundColor Green
}

if ($SkipBuild) {
    Write-Host "==> Skipping native compiler build (-SkipBuild)." -ForegroundColor Yellow
    exit 0
}

Write-Host "==> 6. Checking Clang / LLVM" -ForegroundColor Cyan
$clang = Get-Command clang -ErrorAction SilentlyContinue
if (-not $clang -and (Test-Path "C:\Program Files\LLVM\bin\clang.exe")) {
    $env:PATH = "C:\Program Files\LLVM\bin;$env:PATH"
    $env:BLOOD_CC = "C:\Program Files\LLVM\bin\clang.exe"
    $clang = Get-Command clang -ErrorAction SilentlyContinue
}
if (-not $clang) {
    Write-Warning "clang.exe not found. Install LLVM first (`winget install -e --id LLVM.LLVM`) and re-run."
    exit 1
}

Write-Host "==> 7. Building blood-axiom.exe" -ForegroundColor Cyan
Push-Location $TargetDir
try {
    & $BloodExe --db .\.blood-db-ax build --dev blood.drive.main -o .\blood-axiom.exe
    if ($LASTEXITCODE -ne 0) { throw "blood build failed with exit code $LASTEXITCODE" }
} finally {
    Pop-Location
}

Write-Host ""
Write-Host "Done! Built: $(Join-Path $TargetDir 'blood-axiom.exe')" -ForegroundColor Green
if (-not $z3Cmd) {
    Write-Host "Before running, set: `$env:AXIOM_Z3_PY = `"$VenvPy`"" -ForegroundColor Cyan
}
