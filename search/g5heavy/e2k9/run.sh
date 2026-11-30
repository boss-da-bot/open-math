#!/bin/bash
cd /workspace/open-math/search/g5heavy
s=$1; ( ulimit -v 3000000; timeout ${2:-7200} nice ${PP:-./pathprop} e2k9/spec_$s.model e2k9/$s.pblk > e2k9/$s.log 2>&1 )
