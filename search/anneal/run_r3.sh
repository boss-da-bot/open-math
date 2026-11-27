#!/bin/bash
cd /workspace/open-math/search/anneal
for n in 14 16 18 20 24 28; do for s in 1 2 3 4; do
  RMIN=3 ./sa_r $n 6 10000000 $s | grep -E "score|final" | tail -2 | sed "s/^/n=$n s=$s /"
done; done
