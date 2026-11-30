#!/bin/bash
# opt/run.sh MODEL TAG CAP [BIN] : timed pathprop run, log in opt/TAG.log, wall time appended
cd /workspace/open-math/search/g5heavy
m=$1; t=$2; cap=${3:-3600}; bin=${4:-./pathprop}
s=$(date +%s.%N)
( ulimit -v ${MEMKB:-3000000}; timeout $cap nice $bin $m opt/$t.pblk > opt/$t.log 2>&1 ); rc=$?
echo "WALL $(python3 -c "print(round($(date +%s.%N) - $s,1))") s rc=$rc" >> opt/$t.log
