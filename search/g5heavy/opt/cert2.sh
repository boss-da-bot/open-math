#!/bin/bash
# certify an UNSAT opt/ run (same pipeline as e2k9/cert.sh: independent check_loc2.py rebuild incl. its own brute-force
# verified symmetry-breaking clauses -> standalone CaDiCaL DRAT -> drat-trim).  usage: opt/cert.sh SPEC.py TAG
cd /workspace/open-math/search/g5heavy
sp=$1; n=$2; b=opt/$n; c=$b.chk; f=/tmp/OPT_$n
grep -q '^UNSAT' $b.log || { echo "not UNSAT: $n"; exit 1; }
( ulimit -v ${CERTKB:-7000000}
  NOSOLVE=1 python3 check_loc2.py $sp $b.pblk $f.cnf $f.drat > $c 2>&1 &&
  nice /tmp/cadical/build/cadical -q --binary=false $f.cnf $f.drat >> $c 2>&1
  grep -q 'UNSATISFIABLE' $c && nice /tmp/drat-trim/drat-trim $f.cnf $f.drat -t 50000 2>&1 | grep -av WARN | tail -3 >> $c )
rm -f $f.cnf $f.drat; tail -2 $c
