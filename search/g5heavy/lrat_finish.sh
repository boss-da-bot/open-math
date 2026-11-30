#!/bin/bash
# wait for the CaDiCaL LRAT solve of spec_s8_$1 (pid $2), then lrat-check; on failure keep files and retry with more memory
v=$1; cd /workspace/open-math/search/g5heavy; L=chk_s8_$v.lrat.log
while kill -0 $2 2>/dev/null; do sleep 20; done
grep -q UNSATISFIABLE $L || { echo "no UNSAT line in $L" >> $L; exit 1; }
for mem in 8000000 12000000 15000000; do
  echo "c lrat-check with ulimit -v $mem ($(date +%H:%M))" >> $L
  ( ulimit -v $mem; /tmp/drat-trim/lrat-check /tmp/$v.cnf /tmp/$v.lrat 2>&1 | grep -av '^c WARNING: detected' | tail -8 >> $L )
  grep -qa '^c VERIFIED' $L && { rm -f /tmp/$v.lrat; exit 0; }
  grep -qa 'NOT VERIFIED\|FAILED\|ERROR' $L && ! grep -qa 'Memory allocation' $L && exit 1
done
