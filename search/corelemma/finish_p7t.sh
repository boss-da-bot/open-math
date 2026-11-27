#!/bin/bash
# After buildchunks.py finishes: compile P7TMain against the built P7TCore olean, record axioms.
cd /workspace/open-math/fc && source ~/.elan/env
while pgrep -f buildchunks.py >/dev/null; do sleep 30; done
if [ -f /tmp/p7tc_logs/P7TCore.ok ]; then
  cp ../search/corelemma/P7TMain.lean.tmpl OpenMath/P7TMain.lean
  ( date; lake env lean OpenMath/P7TCore.lean 2>&1 | tail -3 ; echo ---; lake env lean OpenMath/P7TMain.lean; echo exit $?; date ) > /tmp/p7tmain.log 2>&1
else
  echo "P7TCore not built; see /tmp/p7tc_sched.log" > /tmp/p7tmain.log
fi
