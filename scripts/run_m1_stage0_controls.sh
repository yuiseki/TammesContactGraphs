#!/usr/bin/env bash
# Reproducible M1 Stage 0 control runner for N=15 and N=16 (n=8..14 controls).
# Assumes vendor_upstream/tammes-15 (with built plantri, plantri_md5, tfilter) and
# vendor_upstream/tammes-16/unpacked/tammes16-n16-package are present.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

mkdir -p build outputs/raw results
cc -O3 -Wall -Wextra -o build/independent_class_filter scripts/independent_class_filter.c

E_RAW="vendor_upstream/tammes-15/code/impl1/enum/bin/plantri"
E_MD5="vendor_upstream/tammes-15/code/impl1/enum/bin/plantri_md5"
TFILTER="vendor_upstream/tammes-15/code/impl1/rust/target/release/tfilter"
P15="vendor_upstream/tammes-15/data/params15ft.txt"
P16="vendor_upstream/tammes-16/unpacked/tammes16-n16-package/research/queue/data/tammes16/params16ft.txt"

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

python3 scripts/independent_planar_check.py outputs/raw/N15_n12.pc --min-hex 3 > outputs/raw/ind_surv_N15_n12.json
python3 scripts/independent_planar_check.py outputs/raw/N15_n13.pc --min-hex 2 > outputs/raw/ind_surv_N15_n13.json
python3 scripts/independent_planar_check.py outputs/raw/N16_n12.pc --min-hex 4 > outputs/raw/ind_surv_N16_n12.json
python3 scripts/independent_planar_check.py outputs/raw/N16_n13.pc --min-hex 3 > outputs/raw/ind_surv_N16_n13.json

echo "Stage 0 control logs written to outputs/raw/"
