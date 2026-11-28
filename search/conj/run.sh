#!/bin/bash
# usage: run.sh tag "geng flags" n parts
tag=$1; fl=$2; n=$3; P=$4
for i in $(seq 0 $((P-1))); do
  ( nauty-geng $fl -q $n $i/$P | ${CHK:-./chk} > out_${tag}_$i.txt 2> err_${tag}_$i.txt ) &
done
wait
echo DONE $tag $(date)
