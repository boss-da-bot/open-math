#!/bin/bash
# real-graph soundness test over every certified S8 instance, 3 random graphs each (results: embed_results.txt)
cd /workspace/open-math/search/g5heavy/review
out=embed_results.txt; : > $out
run() { # spec checker blk
  head -c 3000000 $3 | head -n -1 > /tmp/eb.blk
  for s in 1 2 3; do
    r=$(timeout 900 python3 embed_test.py $1 $2 /tmp/eb.blk $s 2>&1 | grep -E 'RESULT|Error|assert|Traceback|converge' | tail -1)
    echo "$(basename $1) seed $s: $r" >> $out
  done
}
for v in u4x a4x u3x u2y; do run ../spec_s8_$v.py ../check_loc2.py ../blk/s8_$v.pblk; done
for f in ../split/spec_u1s_*.py; do
  case $f in *6_p6.py|*6_p6_dq.py) continue;; esac
  run $f ../check_loc2.py ${f%.py}.pblk
done
for n in $(cat ../split/L0_leaves.txt); do run ../split/spec_$n.py ../check2.py ../split/spec_$n.pblk; done
echo DONE >> $out
