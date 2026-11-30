#!/bin/bash
# start opt/jobs.txt entries (tag model spec cap binary) whenever fewer than MAXP solvers run; certify every UNSAT.
cd /workspace/open-math/search/g5heavy
MAXP=${MAXP:-7}
job() { opt/run.sh $2 $1 $4 $5; grep -q '^UNSAT' opt/$1.log && opt/cert.sh $3 $1 >> opt/queue.log 2>&1; echo "$(date +%H:%M) done $1: $(grep -m1 -E '^(SAT|UNSAT)' opt/$1.log || echo 'no result (cap)')" >> opt/queue.log; }
while read -r t m s c b; do
  [ -z "$t" ] && continue
  while [ $(( $(pgrep -cx pathprop) + $(pgrep -cx pathprop512) )) -ge $MAXP ]; do sleep 30; done
  echo "$(date +%H:%M) start $t cap ${c}s" >> opt/queue.log
  job $t $m $s $c $b &
  sleep 20
done < opt/jobs.txt
wait
