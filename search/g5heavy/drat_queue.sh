#!/bin/bash
# run pending drat-trim checks strictly one at a time (memory): u2y (after its CaDiCaL finishes), then b5x
cd /workspace/open-math/search/g5heavy
while pgrep -f "drat-trim /tmp/u3x" >/dev/null; do sleep 60; done
while pgrep -f "cadical.*u2y" >/dev/null; do sleep 60; done
if grep -q "UNSATISFIABLE" chk_s8_u2y.log; then
  ( ulimit -v 9000000; /tmp/drat-trim/drat-trim /tmp/u2y.cnf /tmp/u2y.drat -t 40000 2>&1 | grep -v WARN | tail -5 >> chk_s8_u2y.log )
  grep -q "^.\?s VERIFIED" chk_s8_u2y.log && rm -f /tmp/u2y.cnf /tmp/u2y.drat
fi
( ulimit -v 9000000; /tmp/drat-trim/drat-trim /tmp/b5x.cnf /tmp/b5x.drup -t 40000 2>&1 | grep -v WARN | tail -5 >> chk_s8_b5x.log )
grep -q "^.\?s VERIFIED" chk_s8_b5x.log && rm -f /tmp/b5x.cnf /tmp/b5x.drup
