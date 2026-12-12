#!/usr/bin/env bash
# Shared verification entrypoint for GitHub Actions CI and local runs.
#
# Maintenance of explicit build targets:
#   When new M5 Lean modules are proved and ready for verification
#   (e.g., `TammesContactGraphs.GlobalOpt.SphericalFaces` and
#   `TammesContactGraphs.GlobalOpt.Completeness`), add them to `BUILD_TARGETS`
#   below and add their `#print axioms` checks to `scripts/AxiomsM5.lean`.

set -euo pipefail

# Explicit verification build targets (M3/M4 root library + M5 & M6 proved modules).
BUILD_TARGETS=(
  TammesContactGraphs
  TammesContactGraphs.GlobalOpt.Attainment
  TammesContactGraphs.GlobalOpt.ContactGeom
  TammesContactGraphs.GlobalOpt.Normalization
  TammesContactGraphs.GlobalOpt.CombinatorialMap
  TammesContactGraphs.GlobalOpt.ConvexHullTriangulation
  TammesContactGraphs.GlobalOpt.SphericalFaces
  TammesContactGraphs.GlobalOpt.ActiveMapConnectivity
  TammesContactGraphs.GlobalOpt.SphericalPerimeter
  TammesContactGraphs.GlobalOpt.RattlerFaces
  TammesContactGraphs.GlobalOpt.Completeness
  TammesContactGraphs.GlobalOpt.M6TrustedStatements
  TammesContactGraphs.GlobalOpt.M6CommonMap
  TammesContactGraphs.GlobalOpt.M6IntervalAndEuler
  TammesContactGraphs.GlobalOpt.M6Pruning
  TammesContactGraphs.GlobalOpt.M6Completeness
  TammesContactGraphs.GlobalOpt.M7SoundnessLemmas
  TammesContactGraphs.GlobalOpt.M7bBoundaryAndCert
  TammesContactGraphs.GlobalOpt.M7cContractionSoundness
  TammesContactGraphs.GlobalOpt.M8aOptimalityStress
)

LOG_DIR="${CI_LOG_DIR:-/tmp/tammes-lean-ci-logs}"
KEEP_BUILD=0
LEAN_THREADS="${LEAN_NUM_THREADS:-2}"

usage() {
  cat <<'EOF'
Usage: scripts/verify_lean_ci.sh <subcommand> [--log-dir DIR] [--keep-build]

Subcommands:
  env-info   Log Git SHA, Lean version, dependency revisions, and verify pinned files are unmodified.
  hygiene    Run repository Lean hygiene checks (sorry/admit/custom axiom/native_decide/local paths).
  build      Build all explicit M3/M4 and M5 Lean targets (cleans .lake/build unless --keep-build).
  axioms     Run kernel axiom audits (scripts/Axioms.lean and scripts/AxiomsM5.lean).
  summary    Render Markdown resource/status summary from collected metrics.
  all        Run env-info, hygiene, build, axioms, and summary sequentially.
EOF
}

if [[ $# -lt 1 ]]; then
  usage >&2
  exit 2
fi

SUBCMD="$1"
shift

while [[ $# -gt 0 ]]; do
  case "$1" in
    --log-dir)
      LOG_DIR="$2"
      shift 2
      ;;
    --keep-build)
      KEEP_BUILD=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERROR: Unknown argument: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

mkdir -p "$LOG_DIR"
METRICS_FILE="$LOG_DIR/metrics.jsonl"

cmd_env_info() {
  local info_log="$LOG_DIR/env_info.log"
  {
    echo "=== Verification Environment & Pinned Dependencies ==="
    echo "git_sha=$(git rev-parse HEAD)"
    echo "git_branch=$(git rev-parse --abbrev-ref HEAD)"
    echo "lean_toolchain=$(cat lean-toolchain)"
    echo "lean_version=$(lean --version)"
    echo "lake_version=$(lake --version)"
    echo "lean_num_threads=${LEAN_THREADS}"
    echo "manifest_dependencies:"
    python3 -c '
import json, pathlib, subprocess, sys

with open("lake-manifest.json", encoding="utf-8") as f:
    m = json.load(f)

packages_dir = pathlib.Path(m.get("packagesDir", ".lake/packages"))
errors = []

for pkg in m.get("packages", []):
    kind = "inherited" if pkg.get("inherited") else "direct"
    name = pkg.get("name", "")
    rev = pkg.get("rev", "")
    input_rev = pkg.get("inputRev", "")
    url = pkg.get("url", "")
    pkg_type = pkg.get("type", "git")
    dir_name = name.strip("«»")
    pkg_path = packages_dir / dir_name

    head = "N/A"
    if pkg_type == "git":
        if not pkg_path.is_dir():
            head = "MISSING"
            errors.append(f"{name}: package directory missing at {pkg_path}")
        else:
            head = subprocess.check_output(
                ["git", "-C", str(pkg_path), "rev-parse", "HEAD"], text=True
            ).strip()
            if head != rev:
                errors.append(f"{name}: git HEAD {head} != manifest rev {rev}")

    print(f"  - {name} ({kind}): rev={rev} head={head} inputRev={input_rev} url={url}")

if errors:
    for err in errors:
        print(f"ERROR: dependency revision check failed: {err}", file=sys.stderr)
    sys.exit(1)
'
  } | tee "$info_log"

  # Ensure dependency setup did not mutate pinned toolchain or Lake lock files.
  git diff --exit-code -- lean-toolchain lakefile.toml lake-manifest.json
}

cmd_hygiene() {
  python3 scripts/run_measured.py \
    --step hygiene \
    --log-file "$LOG_DIR/hygiene.log" \
    --metrics-file "$METRICS_FILE" \
    -- python3 scripts/check_lean_hygiene.py
}

cmd_build() {
  if [[ "$KEEP_BUILD" -eq 0 ]]; then
    # Never reuse cached build artifacts of this repository's own proofs.
    rm -rf .lake/build
  fi
  env LEAN_NUM_THREADS="$LEAN_THREADS" \
    python3 scripts/run_measured.py \
      --step lake-build \
      --log-file "$LOG_DIR/build.log" \
      --metrics-file "$METRICS_FILE" \
      -- lake build "${BUILD_TARGETS[@]}"
}

verify_axiom_audit_scripts() {
  python3 -c '
import pathlib, re, sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED_MIN_CHECKS = {
    "scripts/Axioms.lean": 23,
    "scripts/AxiomsM5.lean": 125,
    "scripts/AxiomsM6.lean": 15,
    "scripts/AxiomsM7a.lean": 9,
    "scripts/AxiomsM7b.lean": 6,
    "scripts/AxiomsM7c.lean": 6,
    "scripts/AxiomsM8a.lean": 7,
}

errors = []
for rel_path, min_checks in REQUIRED_MIN_CHECKS.items():
    p = pathlib.Path(rel_path)
    if not p.is_file():
        errors.append(f"{rel_path}: missing required axiom audit script")
        continue
    text = p.read_text(encoding="utf-8")
    guards = len(re.findall(r"#guard_msgs\b", text))
    prints = len(re.findall(r"#print\s+axioms\b", text))
    if guards < min_checks or prints < min_checks:
        errors.append(
            f"{rel_path}: expected >= {min_checks} #guard_msgs/#print axioms checks, "
            f"found guards={guards}, prints={prints}"
        )
    if guards != prints:
        errors.append(
            f"{rel_path}: mismatch between #guard_msgs ({guards}) and #print axioms ({prints})"
        )
    for m in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", text):
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        disallowed = sorted(axioms - ALLOWED_AXIOMS)
        if disallowed:
            errors.append(
                f"{rel_path}: disallowed axiom(s) permitted in #guard_msgs: {disallowed}"
            )

if errors:
    for err in errors:
        print(f"ERROR: axiom audit integrity check failed: {err}", file=sys.stderr)
    sys.exit(1)

print("Axiom audit script integrity check PASSED (M3/M4 >= 23, M5 >= 125, M6 >= 15, M7a >= 9, M7b >= 6, M7c >= 6, M8a >= 7, standard axioms only).")
'
}

verify_m6_trusted_sha256() {
  python3 -c '
import hashlib, pathlib, sys
expected = "1125a5c49f339cae14ec1315fc12f620ce396d5904df196a5490cff711e8a1be"
p = pathlib.Path("TammesContactGraphs/GlobalOpt/M6TrustedStatements.lean")
actual = hashlib.sha256(p.read_bytes()).hexdigest()
if actual != expected:
    print(f"ERROR: M6TrustedStatements.lean SHA-256 mismatch: expected {expected}, got {actual}", file=sys.stderr)
    sys.exit(1)
print(f"M6TrustedStatements.lean SHA-256 verified: {actual}")
'
}

cmd_axioms() {
  verify_axiom_audit_scripts
  verify_m6_trusted_sha256

  env LEAN_NUM_THREADS="$LEAN_THREADS" \
    python3 scripts/run_measured.py \
      --step axioms-m3m4 \
      --log-file "$LOG_DIR/axioms_m3m4.log" \
      --metrics-file "$METRICS_FILE" \
      -- lake env lean scripts/Axioms.lean

  env LEAN_NUM_THREADS="$LEAN_THREADS" \
    python3 scripts/run_measured.py \
      --step axioms-m5 \
      --log-file "$LOG_DIR/axioms_m5.log" \
      --metrics-file "$METRICS_FILE" \
      -- lake env lean scripts/AxiomsM5.lean

  env LEAN_NUM_THREADS="$LEAN_THREADS" \
    python3 scripts/run_measured.py \
      --step axioms-m6 \
      --log-file "$LOG_DIR/axioms_m6.log" \
      --metrics-file "$METRICS_FILE" \
      -- lake env lean scripts/AxiomsM6.lean

  env LEAN_NUM_THREADS="$LEAN_THREADS" \
    python3 scripts/run_measured.py \
      --step axioms-m7a \
      --log-file "$LOG_DIR/axioms_m7a.log" \
      --metrics-file "$METRICS_FILE" \
      -- lake env lean scripts/AxiomsM7a.lean

  env LEAN_NUM_THREADS="$LEAN_THREADS" \
    python3 scripts/run_measured.py \
      --step axioms-m7b \
      --log-file "$LOG_DIR/axioms_m7b.log" \
      --metrics-file "$METRICS_FILE" \
      -- lake env lean scripts/AxiomsM7b.lean

  env LEAN_NUM_THREADS="$LEAN_THREADS" \
    python3 scripts/run_measured.py \
      --step axioms-m7c \
      --log-file "$LOG_DIR/axioms_m7c.log" \
      --metrics-file "$METRICS_FILE" \
      -- lake env lean scripts/AxiomsM7c.lean

  env LEAN_NUM_THREADS="$LEAN_THREADS" \
    python3 scripts/run_measured.py \
      --step axioms-m8a \
      --log-file "$LOG_DIR/axioms_m8a.log" \
      --metrics-file "$METRICS_FILE" \
      -- lake env lean scripts/AxiomsM8a.lean

  env LEAN_NUM_THREADS="$LEAN_THREADS" \
    python3 scripts/run_measured.py \
      --step m6-statement-match \
      --log-file "$LOG_DIR/m6_statement_match.log" \
      --metrics-file "$METRICS_FILE" \
      -- lake env lean scripts/CheckM6StatementMatch.lean

  env LEAN_NUM_THREADS="$LEAN_THREADS" \
    python3 scripts/run_measured.py \
      --step m6-statement-match-neg-control \
      --log-file "$LOG_DIR/m6_statement_match_neg_control.log" \
      --metrics-file "$METRICS_FILE" \
      -- python3 -c '
import pathlib, subprocess, sys, tempfile
code = """import TammesContactGraphs.GlobalOpt.M6TrustedStatements
open TammesContactGraphs.GlobalOpt
private theorem checkPropMatch {P : Prop} (hP : P) (Q : Prop) (h : P ↔ Q) : Q := h.mp hP
example : Trusted_tammes17_m6_integrated_completeness :=
  checkPropMatch (trivial : True) Trusted_tammes17_m6_integrated_completeness Iff.rfl
"""
with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", delete=False) as f:
    f.write(code)
    tmp = pathlib.Path(f.name)
try:
    res = subprocess.run(["lake", "env", "lean", str(tmp)], capture_output=True, text=True)
    combined = (res.stdout or "") + "\n" + (res.stderr or "")
    if res.returncode == 0:
        print("ERROR: M6 negative control unexpectedly succeeded!", file=sys.stderr)
        sys.exit(1)
    if not (
        "type mismatch" in combined.lower()
        and "True ↔ Trusted_tammes17_m6_integrated_completeness" in combined
    ):
        print(
            "ERROR: M6 negative control failed for an unexpected reason (missing type-mismatch markers)!",
            file=sys.stderr,
        )
        print(combined, file=sys.stderr)
        sys.exit(1)
    print(f"M6 statement-match negative control PASSED (rejected weakened statement with expected type mismatch, exit={res.returncode}).")
finally:
    tmp.unlink(missing_ok=True)
'
}

cmd_summary() {
  local git_sha lean_ver
  git_sha="$(git rev-parse HEAD 2>/dev/null || echo unknown)"
  lean_ver="$(lean --version 2>/dev/null || echo unavailable)"
  python3 scripts/run_measured.py \
    --render-summary \
    --metrics-file "$METRICS_FILE" \
    --git-sha "$git_sha" \
    --lean-version "$lean_ver" \
    --summary-out "$LOG_DIR/summary.md"
}

case "$SUBCMD" in
  env-info) cmd_env_info ;;
  hygiene)  cmd_hygiene ;;
  build)    cmd_build ;;
  axioms)   cmd_axioms ;;
  summary)  cmd_summary ;;
  all)
    cmd_env_info
    cmd_hygiene
    cmd_build
    cmd_axioms
    cmd_summary
    ;;
  *)
    echo "ERROR: Unknown subcommand: $SUBCMD" >&2
    usage >&2
    exit 2
    ;;
esac
