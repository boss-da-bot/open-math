#!/bin/bash
# usage: cert_run.sh spec_name  -> runs locsat with PATHS_OUT, independent check, drat-trim
s=$1
PATHS_OUT=cert_$s.json NIMG=8 timeout 1500 python3 locsat.py spec_$s.py 40 | tail -1
python3 check_loc.py spec_$s.py cert_$s.json /tmp/$s.cnf /tmp/$s.drup
/tmp/drat-trim/drat-trim /tmp/$s.cnf /tmp/$s.drup -t 5000 | tail -3
