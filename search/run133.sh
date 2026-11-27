#!/bin/bash
# WOWII 133 exhaustive check on C4-free connected graphs. C4 graphs and l<=3 are proven in Lean;
# l>3 needs average degree >3, i.e. e >= floor(1.5n)+1.
cd /workspace/open-math/search
for n in 14 15 16 17; do
  e=$(( 3*n/2 + 1 ))
  for i in 0 1 2 3; do nice nauty-geng -cfq $n $e:100 $i/4 | ./t133 > c133_${n}_$i.log 2>&1 & done; wait
  echo n$n done $(date)
done
