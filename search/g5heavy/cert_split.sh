#!/bin/bash
# certify split-case UNSATs one at a time (small CNFs; 2 GB cap): rebuild with check_loc2 (u1s) / check2 (n4s),
# Glucose4 DRUP, drat-trim. Waits while free memory is below 3 GB.
cd /workspace/open-math/search/g5heavy
while true; do
  did=0
  for log in split/spec_*.log; do
    b=${log%.log}; c=$b.chk
    grep -q '^UNSAT' $log || continue
    grep -qE '^s (VERIFIED|NOT VERIFIED)' $c 2>/dev/null && continue
    [ -f $c.fail ] && continue
    while [ $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) -lt 3000 ]; do sleep 60; done
    chk=check_loc2.py; [[ $b == *n4s* ]] && chk=check2.py
    ( ulimit -v 2000000
      python3 $chk $b.py $b.pblk /tmp/sc.cnf /tmp/sc.drup > $c 2>&1 && \
      /tmp/drat-trim/drat-trim /tmp/sc.cnf /tmp/sc.drup -t 20000 2>&1 | grep -v WARN | tail -3 >> $c ) || touch $c.fail
    grep -q '^s VERIFIED' $c || touch $c.fail
    rm -f /tmp/sc.cnf /tmp/sc.drup; did=1
  done
  [ $did = 0 ] && { pgrep -f run_split.sh >/dev/null || break; sleep 120; }
done
