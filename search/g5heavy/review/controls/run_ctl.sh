#!/bin/bash
cd /workspace/open-math/search/g5heavy
run() { ( ulimit -v 3000000; timeout 3600 ./pathprop review/controls/ctl_$1.model review/controls/ctl_$1.pblk > review/controls/ctl_$1.log 2>&1 ); }
export -f run
printf "%s\n" u4x_rooted u4x_global u3_deg4 u2_deg5 u1_deg6 | xargs -P 3 -I{} bash -c 'run {}'
