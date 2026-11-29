#!/bin/bash
# sequentially certify every pathprop UNSAT (one checker at a time, memory capped)
cd /workspace/open-math/search/g5heavy
while true; do
  for log in runC_s8_*.log; do
    v=${log#runC_s8_}; v=${v%.log}
    grep -q '^UNSAT' $log || continue
    [ -s chk_s8_$v.log ] && grep -q -E 'VERIFIED|NOT VERIFIED|result SAT' chk_s8_$v.log && continue
    pgrep -f "check_loc2.py spec_s8_$v.py" >/dev/null && continue
    pgrep -f "drat-trim /tmp/$v.cnf" >/dev/null && continue
    pgrep -f "drat-trim|check_loc2" >/dev/null && continue   # one at a time
    [ "$v" = u4x ] && continue
    ( ulimit -v 6000000; python3 check_loc2.py spec_s8_$v.py blk/s8_$v.pblk /tmp/$v.cnf /tmp/$v.drup > chk_s8_$v.log 2>&1 && \
      /tmp/drat-trim/drat-trim /tmp/$v.cnf /tmp/$v.drup -t 30000 2>&1 | grep -v WARN | tail -5 >> chk_s8_$v.log; rm -f /tmp/$v.cnf /tmp/$v.drup )
  done
  pgrep -f "pathprop spec" >/dev/null || pgrep -f "drat-trim|check_loc2" >/dev/null || break
  sleep 60
done
