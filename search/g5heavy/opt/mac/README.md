# G5 k = 9 local SAT checks: Mac bundle (2026-11-30)

Source: boss-da-bot/open-math, search/g5heavy (opt/NOTES.md explains the encoding, the symmetry breaking (SB), the
parent chains (PCHAIN) and the lazy triangles (LAZYTRI)).

## Setup (once, about 5 minutes)
    cd ~/g5-runs && tar xzf ~/Downloads/g5-mac-bundle.tar.gz && cd g5-mac
    make                     # builds the vendored CaDiCaL 3.1.0 and bin/pp256, bin/pp512, bin/pp1024 with clang++
    ~/g5-runs/venv/bin/python -c "import pysat; print('pysat ok')"

## Run (overnight; keep the Mac on AC power with the lid open, or use an external display)
    nohup ./run.sh > out/run.out 2>&1 &
    tail -f out/summary.log

run.sh runs the jobs in jobs.txt 4 at a time under `caffeinate -i`, with a per-job time cap. Every UNSAT is certified
(an independent CNF rebuild, a CaDiCaL DRAT proof, then drat-trim), and the proof is deleted after it is checked.
Certificates run one at a time. A proof is capped at PROOF_MAX_GB (default 30), so disk use stays well under 40 GB.
Override with PAR=3, PY=..., DRAT=... if needed.

## Reading the results
* `out/summary.log`: one line per event.
* `CERTIFIED UNSAT`: the local lemma is proved, given the encoding's soundness argument.
* `SAT`: a valid LOCAL picture exists at this depth. It is not a counterexample to the conjecture. It means the
  check is too shallow, and `out/TAG.witness` shows where.
* `NO RESULT`: the job hit its cap.

To stop: `pkill -f run.sh; pkill -f bin/pp`. Rerunning ./run.sh skips jobs that already have a result.
Send back the whole `out/` folder, or just `out/summary.log` and `out/*.chk`.
