#!/bin/bash
# run one split case with pathprop (2 h cap, 3 GB cap); skip if already decided or taken by another worker
cd /workspace/open-math/search/g5heavy
m=$1; b=${m%.model*}; log=$b.log
grep -qE '^(UNSAT|SAT)' $log 2>/dev/null && exit 0
mkdir $b.lock 2>/dev/null || exit 0
[ -s $log ] && ! grep -qE '^(UNSAT|SAT)' $log && [ -n "$(pgrep -f "pathprop $m")" ] && exit 0
ulimit -v 3000000
timeout 7200 ./pathprop $m $b.pblk > $log 2>&1
