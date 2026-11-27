#!/bin/bash
cd /workspace/open-math/search/anneal
for n in 12 14 16 18 20 24 28 32; do for s in 1 2 3 4 5 6; do
  ./sa $n 6 20000000 $s | grep -E "score [0-9]|final" | tail -2 | sed "s/^/n=$n s=$s /"
done; done
