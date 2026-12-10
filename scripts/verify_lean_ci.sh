#!/usr/bin/env bash
# Shared verification entrypoint for GitHub Actions CI and local runs.
#
# Maintenance of explicit build targets:
#   When new M5 Lean modules are proved and ready for verification
#   (e.g., `TammesContactGraphs.GlobalOpt.SphericalFaces` and
#   `TammesContactGraphs.GlobalOpt.Completeness`), add them to `BUILD_TARGETS`
#   below and add their `#print axioms` checks to `scripts/AxiomsM5.lean`.

set -euo pipefail

# Explicit verification build targets (M3/M4 root library + M5 proved modules).
BUILD_TARGETS=(
  TammesContactGraphs
  TammesContactGraphs.GlobalOpt.Attainment
  TammesContactGraphs.GlobalOpt.ContactGeom
  TammesContactGraphs.GlobalOpt.Normalization
  TammesContactGraphs.GlobalOpt.CombinatorialMap
  TammesContactGraphs.GlobalOpt.ConvexHullTriangulation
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
import json
with open("lake-manifest.json", encoding="utf-8") as f:
    m = json.load(f)
for pkg in m.get("packages", []):
    kind = "inherited" if pkg.get("inherited") else "direct"
    name = pkg.get("name")
    rev = pkg.get("rev")
    input_rev = pkg.get("inputRev")
    url = pkg.get("url")
    print(f"  - {name} ({kind}): rev={rev} inputRev={input_rev} url={url}")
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

cmd_axioms() {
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
