#!/bin/sh
# Lemma C_l check: states with L(r) <= l (should give 0 violations) and a control with L(r) <= 12 (should fail).
for l in 7 8 9; do for sd in $(seq 1 30); do
  timeout 60 /tmp/e2s 11 4 $l 200000 $sd /tmp/dC_${l}_${sd}.txt 2 >/dev/null
  timeout 300 python3 lemmaC.py /tmp/dC_${l}_${sd}.txt $l | tail -1
done; done
