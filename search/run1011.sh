#!/bin/bash
cd /workspace/open-math/search
for i in 0 1 2 3 4 5 6 7; do nauty-geng -cq 10 $i/8 | ./wow 1 > w10_$i.log 2>&1 & done; wait
echo n10done $(date)
for i in 0 1 2 3 4 5 6 7; do nauty-geng -cq 11 $i/8 | ./wow 0 > w11_$i.log 2>&1 & done; wait
echo n11done $(date)
