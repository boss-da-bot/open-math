#!/bin/bash
# build one generated case file; log time, peak memory and status
cd /workspace/open-math/fc && source ~/.elan/env
O=.lake/build/lib/lean/OpenMath; f=$1; L=/workspace/open-math/search/allTri/lean
s=$(date +%s)
lake env lean -o $O/$f.olean -i $O/$f.ilean OpenMath/$f.lean > $L/log_$f.txt 2>&1 &
p=$!; pk=0
while kill -0 $p 2>/dev/null; do m=$(ps -o rss= --ppid $p | sort -n | tail -1); [ -n "$m" ] && [ "$m" -gt "$pk" ] && pk=$m; sleep 3; done
wait $p; rc=$?
echo "$f rc=$rc secs=$(( $(date +%s) - s )) peakKB=$pk" >> $L/build_status.txt
