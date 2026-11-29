#!/bin/bash
# certify spec_s8_$1 UNSAT: rebuild CNF independently (check_loc2 NOSOLVE=1), standalone CaDiCaL (DRAT), drat-trim.
# usage: cert_cadical.sh v [solve_mem_kb] [drat_mem_kb]; files are kept unless drat-trim says VERIFIED
v=$1; cd /workspace/open-math/search/g5heavy
if [ ! -s /tmp/$v.drat ]; then
  ( ulimit -v ${2:-6000000}
    NOSOLVE=1 python3 check_loc2.py spec_s8_$v.py blk/s8_$v.pblk /tmp/$v.cnf /tmp/$v.drat > chk_s8_$v.log 2>&1 || exit 1
    /tmp/cadical/build/cadical -q --binary=false /tmp/$v.cnf /tmp/$v.drat >> chk_s8_$v.log 2>&1 ) || exit 1
fi
( ulimit -v ${3:-10000000}; /tmp/drat-trim/drat-trim /tmp/$v.cnf /tmp/$v.drat -t 40000 2>&1 | grep -v WARN | tail -5 >> chk_s8_$v.log )
grep -q "^.\?s VERIFIED" chk_s8_$v.log && rm -f /tmp/$v.cnf /tmp/$v.drat
