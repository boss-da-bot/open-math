#!/bin/bash
cd /workspace/open-math/search/tri
for i in 0 1 2 3; do nice nauty-geng -cfq -d2 16 $i/4 | ./core3 3 7 > core3_16_$i.log 2>&1 & done; wait
echo n16 done $(date) >> run16.log
