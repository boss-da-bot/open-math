#!/bin/bash
# opt/job.sh TAG MODEL SPEC CAP BIN : run + certify-if-UNSAT + log to opt/queue.log
cd /workspace/open-math/search/g5heavy
echo "$(date +%H:%M) start $1 cap ${4}s" >> opt/queue.log
opt/run2.sh $2 $1 $4 $5; grep -q '^UNSAT' opt/$1.log && opt/cert2.sh $3 $1 >> opt/queue.log 2>&1
echo "$(date +%H:%M) done $1: $(grep -m1 -E '^(SAT|UNSAT)' opt/$1.log || echo 'no result (cap)')" >> opt/queue.log
