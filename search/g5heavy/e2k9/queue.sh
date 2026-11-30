#!/bin/bash
# start the D8 cases one at a time whenever fewer than 8 pathprop solvers are running (never preempts anything),
# and certify every e2k9 run that ends UNSAT (cert.sh, also only when a core is free). Log: e2k9/queue.log
cd /workspace/open-math/search/g5heavy
todo="d8_31P d8_23P d8_40P d8_15P d8_07P"
busy() { pgrep -cx 'pathprop|pathprop512|drat-trim|cadical' ; }
while :; do
  for n in $(ls e2k9/*.log | sed 's|e2k9/||; s|\.log||'); do
    [ "$n" = queue ] && continue
    if grep -q '^UNSAT' e2k9/$n.log && [ ! -f e2k9/$n.chk ] && [ $(busy) -lt 8 ]; then
      echo "$(date +%H:%M) cert $n" >> e2k9/queue.log; e2k9/cert.sh $n >> e2k9/queue.log 2>&1
    fi
  done
  set -- $todo
  if [ -n "$1" ] && [ $(busy) -lt 8 ]; then
    echo "$(date +%H:%M) start $1" >> e2k9/queue.log
    nohup e2k9/run.sh $1 >/dev/null 2>&1 &
    todo="${todo#$1}"; todo="${todo# }"; sleep 60
  fi
  [ -z "$todo" ] && ! pgrep -f 'e2k9/spec_' >/dev/null && break
  sleep 120
done
echo "$(date +%H:%M) queue done" >> e2k9/queue.log
