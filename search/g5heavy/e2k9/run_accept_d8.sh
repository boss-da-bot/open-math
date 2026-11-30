#!/bin/bash
cd /workspace/open-math/search/g5heavy; out=e2k9/accept_d8.txt; : > $out
for c in 07 15 23 31 40; do
  echo "d8_${c}P seed 1: $(timeout 1800 python3 e2k9/accept_ball.py e2k9/spec_d8_${c}P.py 1 2>&1 | tail -1)" >> $out
  echo "d8_${c}P seed 2 (checker CNF): $(CHECKER=check_loc2.py timeout 1800 python3 e2k9/accept_ball.py e2k9/spec_d8_${c}P.py 2 2>&1 | tail -1)" >> $out
done
echo "d8_40P seed 1 edge_hw: $(timeout 1800 python3 e2k9/accept_ball.py e2k9/spec_d8_40P.py 1 edge_hw 2>&1 | tail -1)" >> $out
echo DONE >> $out
