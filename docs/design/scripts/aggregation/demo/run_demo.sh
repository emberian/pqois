#!/bin/bash
# Run on the build host inside the lane directory:  bash run_demo.sh SET N M NI OUT
# Builds nothing.  Needs target/release/dovetail and target/release/examples/bft_scenarios.
set -euo pipefail
SET=$1; N=$2; M=$3; NI=$4; OUT=$5
BIN=${DOVETAIL:-/srv/lanes/pqois-agg/dovetail/target/release}
rm -rf "$OUT"; mkdir -p "$OUT"
"$BIN/examples/bft_scenarios" "$SET" "$OUT" "$N" "$M" "$NI" > "$OUT/generate.json"
for s in qc_a qc_b tc cut pad_attack; do
  rec=$(python3 -I -c "import json,sys; print(json.load(open('$OUT/manifest.json'))['$s']['records'])")
  "$BIN/dovetail" --parameter-set "$SET" prove --input "$OUT/$s.bin" --records "$rec" --out "$OUT/$s" > "$OUT/$s.prove.json"
done
python3 -I "$(dirname "$0")/judge.py" "$OUT" "$BIN/dovetail" "$SET" | tee "$OUT/judge.txt"
