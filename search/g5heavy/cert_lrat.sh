#!/bin/bash
# certify spec_s8_$1 via LRAT: the CNF /tmp/$1.cnf was rebuilt independently by check_loc2.py (NOSOLVE=1, as in
# cert_cadical.sh); standalone CaDiCaL writes an LRAT proof, lrat-check (from the drat-trim repo) checks it.
v=$1; cd /workspace/open-math/search/g5heavy; L=chk_s8_$v.lrat.log
[ -s /tmp/$v.cnf ] || { NOSOLVE=1 python3 check_loc2.py spec_s8_$v.py blk/s8_$v.pblk /tmp/$v.cnf /tmp/$v.unused > $L 2>&1 || exit 1; }
( ulimit -v ${2:-6000000}; /tmp/cadical/build/cadical -q --lrat --binary=false /tmp/$v.cnf /tmp/$v.lrat >> $L 2>&1 )
grep -q UNSATISFIABLE $L || exit 1
( ulimit -v ${3:-8000000}; /tmp/drat-trim/lrat-check /tmp/$v.cnf /tmp/$v.lrat 2>&1 | tail -8 >> $L )
grep -qa "^c VERIFIED" $L && rm -f /tmp/$v.lrat
