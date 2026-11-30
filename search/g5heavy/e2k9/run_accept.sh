#!/bin/bash
cd /workspace/open-math/search/g5heavy; out=e2k9/accept_results.txt; : > $out
for f in r2gP d9gP s10gP d7gP; do for s in 1 2 3; do echo "$f seed $s: $(timeout 1800 python3 e2k9/accept_ball.py e2k9/spec_$f.py $s 2>&1 | tail -1)" >> $out; done
  echo "$f seed 1 edge_hw: $(timeout 1800 python3 e2k9/accept_ball.py e2k9/spec_$f.py 1 edge_hw 2>&1 | tail -1)" >> $out; done
echo DONE >> $out
