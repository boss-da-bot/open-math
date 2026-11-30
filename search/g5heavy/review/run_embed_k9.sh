#!/bin/bash
# real-graph acceptance + planted-error tests for the k = 9 specs (results: embed_k9.txt)
cd /workspace/open-math/search/g5heavy/review
out=embed_k9.txt; : > $out
one() { # spec checker blk seed [mutate]
  head -c 3000000 $3 | head -n -1 > /tmp/eb9_$$.blk
  r=$(timeout 1200 python3 embed_test.py $1 $2 /tmp/eb9_$$.blk $4 $5 2>&1 | grep -E 'RESULT|Error|assert|Traceback|converge' | tail -1)
  echo "$(basename $1) seed $4 ${5:-real}: $r" >> $out
}
one ../spec_s8_u4x.py ../check_loc2.py ../blk/s8_u4x.pblk 1          # regression after the DMIN/HDEG edit
for v in u4 u3 u2; do
  for s in 1 2 3; do one ../k9/spec_s9_$v.py ../check_loc2.py ../k9/s9_$v.pblk $s; done
  one ../k9/spec_s9_$v.py ../check_loc2.py ../k9/s9_$v.pblk 1 edge_ht
  one ../k9/spec_s9_$v.py ../check_loc2.py ../k9/s9_$v.pblk 1 deg5
done
echo DONE >> $out
