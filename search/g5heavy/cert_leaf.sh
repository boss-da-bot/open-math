#!/bin/bash
# certify L0 leaf cases (split/L0_leaves.txt) via the CaDiCaL path: check2.py rebuilds the CNF independently (NOSOLVE),
# standalone CaDiCaL writes a DRAT proof, drat-trim checks it. Result in split/spec_<case>.chkc. Several workers may run;
# a lock dir per case keeps them apart; a worker starts a case only when MemAvailable >= 3 GB.
cd /workspace/open-math/search/g5heavy
ok() { grep -qaE '^.?s VERIFIED' split/spec_$1.chk split/spec_$1.chkc 2>/dev/null; }
for n in $(cat split/L0_leaves.txt); do
  ok $n && continue
  [ -f split/spec_$n.chkc.fail ] && continue
  mkdir split/spec_$n.clock 2>/dev/null || continue
  while [ $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) -lt 3000 ]; do sleep 30; done
  b=split/spec_$n; c=$b.chkc; f=/tmp/L_$n
  ( ulimit -v 3500000
    NOSOLVE=1 python3 check2.py $b.py $b.pblk $f.cnf $f.drat > $c 2>&1 &&
    /tmp/cadical/build/cadical -q --binary=false $f.cnf $f.drat >> $c 2>&1
    grep -q 'UNSATISFIABLE' $c && /tmp/drat-trim/drat-trim $f.cnf $f.drat -t 20000 2>&1 | grep -av WARN | tail -3 >> $c )
  ok $n || touch $c.fail
  rm -f $f.cnf $f.drat
done
