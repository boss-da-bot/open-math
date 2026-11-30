#!/bin/bash
# certify an UNSAT e2k9 run: check_loc2.py (independent rebuild, now with UBALL/PARENTS) writes the CNF from the
# spec and the pathprop clause log (validating every C/P line), standalone CaDiCaL writes a DRAT proof, drat-trim
# checks it. Result in e2k9/<name>.chk.   usage: e2k9/cert.sh d9gP
cd /workspace/open-math/search/g5heavy
n=$1; b=e2k9/$n; c=$b.chk; f=/tmp/E2_$n
grep -q '^UNSAT' $b.log || { echo "not UNSAT: $n"; exit 1; }
( ulimit -v 3500000
  NOSOLVE=1 python3 check_loc2.py e2k9/spec_$n.py $b.pblk $f.cnf $f.drat > $c 2>&1 &&
  /tmp/cadical/build/cadical -q --binary=false $f.cnf $f.drat >> $c 2>&1
  grep -q 'UNSATISFIABLE' $c && /tmp/drat-trim/drat-trim $f.cnf $f.drat -t 50000 2>&1 | grep -av WARN | tail -3 >> $c )
rm -f $f.cnf $f.drat; tail -2 $c
