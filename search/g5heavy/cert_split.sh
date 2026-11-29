#!/bin/bash
# certify split-case UNSATs one at a time (2-3 GB cap): rebuild with check_loc2 (u1s) / check2 (n4*: parent chains),
# Glucose4 DRUP, drat-trim. Waits while free memory is below 3 GB or another small check is running.
cd /workspace/open-math/search/g5heavy
while true; do
  did=0
  for log in split/spec_*.log; do
    b=${log%.log}; c=$b.chk; n=$(basename $b)
    grep -q '^UNSAT' $log || continue
    grep -qE '^.?s (VERIFIED|NOT VERIFIED)' $c 2>/dev/null && continue
    [ -f $c.fail ] && continue
    while pgrep -f "drat-trim /tmp/sc" >/dev/null || [ $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) -lt 3000 ]; do sleep 60; done
    grep -qE '^.?s (VERIFIED|NOT VERIFIED)' $c 2>/dev/null && continue
    chk=check_loc2.py; [[ $n == *n4* ]] && chk=check2.py
    ( ulimit -v 3000000
      python3 $chk $b.py $b.pblk /tmp/c_$n.cnf /tmp/c_$n.drup > $c 2>&1 && \
      /tmp/drat-trim/drat-trim /tmp/c_$n.cnf /tmp/c_$n.drup -t 20000 2>&1 | grep -v WARN | tail -3 >> $c )
    grep -q '^.\?s VERIFIED' $c || touch $c.fail
    rm -f /tmp/c_$n.cnf /tmp/c_$n.drup; did=1
  done
  [ $did = 0 ] && { pgrep -f run_split.sh >/dev/null || pgrep -f "drat-trim /tmp/sc" >/dev/null || break; sleep 120; }
done
