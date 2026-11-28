#!/bin/bash
# Regenerate lean/OpenMath/P7TC_*.lean and P7TCore.lean from the compressed certificate
# search/corelemma/core7t_A4.body.gz (body sha256 0e6e878cc4dcb71f88e8c8ae8b7d0ca479f81c9752cba58af18da6a08c968759),
# then copy P7TMain.lean.tmpl to the same directory.
# Usage: from the repo root, bash search/corelemma/regen_p7t.sh [outdir]
# Default outdir is lean/OpenMath. Split uses maxlines 5000 (169 chunks + P7TCore).
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
OUT=${1:-"$ROOT/lean/OpenMath"}
mkdir -p "$OUT"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
gzip -dc "$ROOT/search/corelemma/core7t_A4.body.gz" > "$TMP/core7t_A4.body"
python3 "$ROOT/search/corelemma/splitdag.py" "$TMP/core7t_A4.body" "$OUT" 5000
cp "$ROOT/search/corelemma/P7TMain.lean.tmpl" "$OUT/P7TMain.lean"
echo "wrote P7TC_*.lean, P7TCore.lean, P7TMain.lean to $OUT"
