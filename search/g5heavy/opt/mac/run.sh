#!/bin/bash
# G5 k=9 local SAT checks on macOS. Usage:   ./run.sh            (all jobs in jobs.txt, 4 in parallel)
#                                             ./run.sh one TAG SPEC CAP   (a single job)
# Logs: out/TAG.log (solver), out/TAG.chk (certificate), out/summary.log (one line per event).
# Every UNSAT is certified: check_loc2.py rebuilds the CNF independently, CaDiCaL writes a DRAT proof, drat-trim checks
# it, and the proof is deleted afterwards. Certification runs one at a time (lock) to bound disk use.
set -u
cd "$(dirname "$0")"
PY=${PY:-$HOME/g5-runs/venv/bin/python}
DRAT=${DRAT:-$HOME/g5-runs/drat-trim/drat-trim}
PAR=${PAR:-4}
PROOF_MAX_GB=${PROOF_MAX_GB:-30}
mkdir -p out
log() { echo "$(date '+%d/%m %H:%M') $*" | tee -a out/summary.log; }
if [ "${1:-}" != one ]; then
  [ -x bin/pp512 ] || { echo "run 'make' first"; exit 1; }
  [ -x "$PY" ] || { echo "python venv not found at $PY (set PY=...)"; exit 1; }
  [ -x "$DRAT" ] || { echo "drat-trim not found at $DRAT (set DRAT=...)"; exit 1; }
  log "run.sh start: $(grep -vc '^#' jobs.txt) jobs, $PAR parallel"
  grep -v '^#' jobs.txt | grep . | caffeinate -i xargs -P "$PAR" -L 1 ./run.sh one
  log "run.sh: all jobs finished"
  exit 0
fi
TAG=$2; SPEC=$3; CAP=$4
M=out/$TAG.model; P=out/$TAG.pblk
if grep -qE '^(SAT|UNSAT)' out/$TAG.log 2>/dev/null; then log "$TAG: already has a result, skipped"; exit 0; fi
log "$TAG: generating model"
MODEL_OUT=$M "$PY" export_model.py "$SPEC" > out/$TAG.gen 2>&1 || { log "$TAG: model generation FAILED (see out/$TAG.gen)"; exit 0; }
N=$(head -1 $M | cut -d' ' -f1)
if [ "$N" -le 256 ]; then BIN=bin/pp256; elif [ "$N" -le 512 ]; then BIN=bin/pp512; else BIN=bin/pp1024; fi
log "$TAG: solving (N=$N, cap ${CAP}s)"
rm -f $P $P.sat
start=$(date +%s)
perl -e 'alarm shift; exec @ARGV' "$CAP" nice $BIN $M $P > out/$TAG.log 2>&1
rc=$?
echo "WALL $(( $(date +%s) - start )) s rc=$rc" >> out/$TAG.log
rm -f $M                                   # regenerable, large
RES=$(grep -m1 -oE '^(SAT|UNSAT)' out/$TAG.log || echo "NO RESULT (cap or crash rc=$rc)")
log "$TAG: $RES after $(( $(date +%s) - start )) s"
if [ "$RES" = UNSAT ]; then
  while ! mkdir out/.certlock 2>/dev/null; do sleep 30; done
  C=out/$TAG.chk; F=out/cert_$TAG
  log "$TAG: certifying"
  NOSOLVE=1 "$PY" check_loc2.py "$SPEC" $P $F.cnf $F.drat > $C 2>&1 &&
  ( ulimit -f $(( PROOF_MAX_GB * 1024 * 1024 )); nice bin/cadical -q --binary=false $F.cnf $F.drat >> $C 2>&1 )
  grep -q '^s UNSATISFIABLE' $C && nice "$DRAT" $F.cnf $F.drat -t 200000 2>&1 | grep -av WARN | tail -3 >> $C
  rm -f $F.cnf $F.drat; rmdir out/.certlock
  if grep -q 's VERIFIED' $C; then log "$TAG: CERTIFIED UNSAT (drat-trim VERIFIED)"; else log "$TAG: certificate NOT verified, see $C"; fi
fi
if [ "$RES" = SAT ]; then
  { "$PY" validate_sat.py "$SPEC" $P.sat; "$PY" witness_info.py "$SPEC" $P.sat; } > out/$TAG.witness 2>&1
  log "$TAG: SAT witness check: $(head -1 out/$TAG.witness) (a SAT local picture is NOT a counterexample; see README)"
fi
[ -f $P ] && gzip -f $P
