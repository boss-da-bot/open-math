#!/bin/bash
# WOWII 133 on connected girth>=5 graphs with average degree > 3 (needed for l > 3), n = 16..20.
cd /workspace/open-math/search
for n in 16 17 18 19 20; do
  e=$(( 3*n/2 + 1 ))
  for i in 0 1 2 3; do nice nauty-geng -ctfq $n $e:100 $i/4 | ./t133 > tf133_${n}_$i.log 2>&1 & done; wait
  echo n$n done $(date) >> run_tf.log
done
