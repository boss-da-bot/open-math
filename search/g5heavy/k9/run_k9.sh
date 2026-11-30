#!/bin/bash
# run one k=9 spec with pathprop: 4 h cap, 3.5 GB cap
cd /workspace/open-math/search/g5heavy
s=$1; ( ulimit -v 3500000; timeout 14400 ./pathprop k9/spec_s9_$s.model k9/s9_$s.pblk > k9/s9_$s.log 2>&1 )
