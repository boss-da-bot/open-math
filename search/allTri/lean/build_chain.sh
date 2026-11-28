#!/bin/bash
# build all files of one case in import order; stop at the first failure
L=/workspace/open-math/search/allTri/lean; idx=$1
while [ ! -f $L/gen/chain_$idx.txt ]; do sleep 5; done
mkdir $L/lock_$idx 2>/dev/null || exit 0
for f in $(cat $L/gen/chain_$idx.txt); do
  cp $L/gen/$f.lean /workspace/open-math/fc/OpenMath/
  $L/bc.sh $f
  grep -q "^$f rc=0 " $L/build_status.txt || { echo "case $idx FAILED at $f" >> $L/build_status.txt; exit 1; }
done
echo "case $idx OK" >> $L/build_status.txt
