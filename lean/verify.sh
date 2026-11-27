#!/bin/bash
# Re-checks every OpenMath file against formal-conjectures @ 9097e2f90e66 and collects #print axioms output.
# Run from the repo root after the setup in README.md (fc/ = formal-conjectures checkout with lean/lakefile.toml.patched).
set -e
source ~/.elan/env
cp lean/OpenMath/*.lean fc/OpenMath/
cd fc
lake build FormalConjectures.WrittenOnTheWallII.GraphConjecture72 OpenMath.WOWII84 OpenMath.WOWII133L4 OpenMath.P7Count >/dev/null
for f in Chung WOWII84 WOWII133 P5Free P6Free P6FreeCore P6FreeMain WOWII133L3 P6Core P6Count WOWII133L4 P7Core P7Count WOWII133Summary WOWII72 P7TCount; do
  lake env lean OpenMath/$f.lean 2>&1 | grep -E "depends on axioms|error|sorry" -A2 | grep -v "^--$" || true
done
