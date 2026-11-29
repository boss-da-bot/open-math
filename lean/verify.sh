#!/bin/bash
# Re-checks every OpenMath file against formal-conjectures @ 9097e2f90e66 and collects #print axioms output.
# Run from the repo root after the setup in README.md (fc/ = formal-conjectures checkout with lean/lakefile.toml.patched).
#
# The P7T certificate (P7TC_0..168 + P7TCore, about 829k lines) must be built with at most 3 lean
# processes at a time, about 4-5 GB each. A default `lake build OpenMath` can run out of memory.
# This script uses search/corelemma/buildchunks.py (budget 3.5, weight max(1, lines/5000)).
set -e
source ~/.elan/env
cp lean/OpenMath/*.lean fc/OpenMath/
cd fc
lake build FormalConjectures.WrittenOnTheWallII.GraphConjecture72 OpenMath.WOWII84 OpenMath.WOWII133L4 OpenMath.P7Count >/dev/null
# Small files first. WOWII133Summary now imports the certificate, so it is checked after that build.
for f in DoubleExt Chung WOWII84 WOWII133 P5Free P6Free P6FreeCore P6FreeMain WOWII133L3 K4Reduction P6Core P6Count WOWII133L4 P7Core P7Count WOWII72 P7TCount; do
  lake env lean OpenMath/$f.lean 2>&1 | grep -E "depends on axioms|error|sorry" -A2 | grep -v "^--$" || true
done

# Certificate: memory-aware build, then axiom check of P7TCore, P7TMain, Girth5P8, EndTriP8, and the updated summary.
# P7TMain, Girth5P8 and EndTriP8 are compiled with -o so the summary (which imports them) sees fresh .olean files.
python3 ../search/corelemma/buildchunks.py 3.5
O=.lake/build/lib/lean/OpenMath
for f in P7TMain Girth5P8 EndTriP8; do
  lake env lean -o $O/$f.olean -i $O/$f.ilean OpenMath/$f.lean 2>&1 | grep -E "depends on axioms|error|sorry" -A2 | grep -v "^--$" || true
done
# Sub-lemmas towards (K4); imports Girth5P8.
lake env lean -o $O/TwoGeodesics.olean -i $O/TwoGeodesics.ilean OpenMath/TwoGeodesics.lean 2>&1 | grep -E "depends on axioms|error|sorry" -A2 | grep -v "^--$" || true
# (K4) at eccentricity >= 5; imports TwoGeodesics and K4Reduction.
lake env lean -o $O/K4Reduction.olean -i $O/K4Reduction.ilean OpenMath/K4Reduction.lean >/dev/null 2>&1 || true
lake env lean OpenMath/K4Ecc5.lean 2>&1 | grep -E "depends on axioms|error|sorry" -A2 | grep -v "^--$" || true
# (K4) at eccentricity 4, then the centre case, then WOWII 133 for all l<=4.
# Imports: K4Ecc4 <- K4Ecc5, K4Centre <- K4Ecc4, WOWII133L4All <- P7TMain and K4Centre.
for f in K4Ecc4 K4Centre; do
  lake env lean -o $O/$f.olean -i $O/$f.ilean OpenMath/$f.lean 2>&1 | grep -E "depends on axioms|error|sorry" -A2 | grep -v "^--$" || true
done
lake env lean OpenMath/WOWII133L4All.lean 2>&1 | grep -E "depends on axioms|error|sorry" -A2 | grep -v "^--$" || true
# RadFourP8 (rad >= 4, min degree >= 3 => induced P8): RadFourBase, the generated chains RadFourC*.lean
# (files <= 300 KB, listed in import order in lean/radfour_order.txt), then RadFourP8. Sequential, about
# 20 s and 1-2 GB per file on top of the shared imports (about an hour in total).
while read f; do
  lake env lean -o $O/$f.olean -i $O/$f.ilean OpenMath/$f.lean 2>&1 | grep -E "depends on axioms|error|sorry" -A2 | grep -v "^--$" || true
done < ../lean/radfour_order.txt
for f in P7TCore WOWII133Summary; do
  lake env lean OpenMath/$f.lean 2>&1 | grep -E "depends on axioms|error|sorry" -A2 | grep -v "^--$" || true
done
