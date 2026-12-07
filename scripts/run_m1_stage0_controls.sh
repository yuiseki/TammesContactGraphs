#!/usr/bin/env bash
# Reproducible M1 Stage 0 control runner for N=15 and N=16 inside the shared cgroup slice.
# Assumes vendor_upstream/tammes-15 (with built plantri, plantri_md5, tfilter) and
# vendor_upstream/tammes-16/unpacked/tammes16-n16-package are present for --mode all.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

MODE="all"
TELEMETRY_OUT="$ROOT/outputs/raw/stage0_run_telemetry.json"
PASS_ARGS=()

while [[ $# -gt 0 ]]; do
  case "$1" in
    --mode)
      [[ $# -ge 2 ]] || { echo "Missing argument for --mode" >&2; exit 2; }
      MODE="$2"
      PASS_ARGS+=("$1" "$2")
      shift 2
      ;;
    --telemetry-out)
      [[ $# -ge 2 ]] || { echo "Missing argument for --telemetry-out" >&2; exit 2; }
      TELEMETRY_OUT="$2"
      shift 2
      ;;
    -h|--help)
      echo "Usage: $0 [--mode all|small] [--telemetry-out PATH]" >&2
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

if [[ "$MODE" != "all" && "$MODE" != "small" ]]; then
  echo "ERROR: --mode must be 'all' or 'small', got '$MODE'" >&2
  exit 2
fi

if [[ "${TAMMES17_IN_SHARED_CGROUP:-0}" != "1" ]]; then
  exec "$ROOT/scripts/run_in_shared_cgroup.sh" \
    --telemetry-out "$TELEMETRY_OUT" \
    -- bash "$ROOT/scripts/run_m1_stage0_controls.sh" "${PASS_ARGS[@]}"
fi

mkdir -p build outputs/raw results
cc -O3 -Wall -Wextra -o build/independent_class_filter scripts/independent_class_filter.c

E_RAW="vendor_upstream/tammes-15/code/impl1/enum/bin/plantri"
E_MD5="vendor_upstream/tammes-15/code/impl1/enum/bin/plantri_md5"
TFILTER="vendor_upstream/tammes-15/code/impl1/rust/target/release/tfilter"
P15="vendor_upstream/tammes-15/data/params15ft.txt"
P16="vendor_upstream/tammes-16/unpacked/tammes16-n16-package/research/queue/data/tammes16/params16ft.txt"

if [[ "$MODE" == "all" ]]; then
  "$E_RAW" -p 10 > outputs/raw/raw_n10.pc 2>/dev/null

  for n in 8 9 10 11 12; do
    "$E_RAW" -p "$n" 2>/dev/null | ./build/independent_class_filter > "outputs/raw/ind_n${n}.txt"
    "$E_MD5" -p -f6 -u "$n" 2> "outputs/raw/pmd5_n${n}.txt" || true
  done

  for spec in "15:$P15:12:3" "15:$P15:13:2" "16:$P16:12:4" "16:$P16:13:3" "16:$P16:14:2"; do
    IFS=: read -r N P n k <<< "$spec"
    "$E_MD5" -p -f6 "$n" 2> "outputs/raw/N${N}_n${n}_plantri.log" \
      | "$TFILTER" "$P" --no-face --no-cuts --iso "$k" -o "outputs/raw/N${N}_n${n}.pc" \
      2> "outputs/raw/N${N}_n${n}_tfilter.log"
  done
else
  # Small mode: run only n=8,9 live filter comparisons; do NOT re-run large enumerations.
  for n in 8 9; do
    "$E_RAW" -p "$n" 2>/dev/null | ./build/independent_class_filter > "outputs/raw/ind_n${n}.txt"
    "$E_MD5" -p -f6 -u "$n" 2> "outputs/raw/pmd5_n${n}.txt" || true
  done
fi

# Independent streaming verification of all survivor files (including N16_n14)
for item in "N15_n12:3" "N15_n13:2" "N16_n12:4" "N16_n13:3" "N16_n14:2"; do
  IFS=: read -r stem minhex <<< "$item"
  pc="outputs/raw/${stem}.pc"
  if [[ -f "$pc" ]]; then
    python3 scripts/independent_planar_check.py "$pc" --min-hex "$minhex" > "outputs/raw/ind_surv_${stem}.json"
  elif [[ "$MODE" == "all" ]]; then
    echo "ERROR: missing expected survivor file $pc" >&2
    exit 1
  fi
done

echo "Stage 0 control (${MODE}) logs written to outputs/raw/"
