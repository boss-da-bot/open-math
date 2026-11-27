# open-math

Attempts at open problems from google-deepmind/formal-conjectures, done on the Grok Bot box.
See NOTES.md. Lean files are in `lean/OpenMath/`. They import upstream formal-conjectures @ 9097e2f90e66.
Brute-force search code is in `search/`.

Main results (all machine-checked, axioms propext / Classical.choice / Quot.sound only, see `lean/axioms_output.txt`):
- WOWII 133 (upstream real form) for every connected graph with l(G) <= 3, and with l(G) <= 4 when rad(G) is not 3 or 4
  (`WOWII133L3.lean`, `WOWII133L4.lean`). Floor form: l(G) < 4, and l(G) < 5 when rad(G) is not 3 or 4.
- Chung's theorem path >= 2 rad - 1 (`Chung.lean`).
- WOWII 133 for rad(G) + l(G) <= 6, and for triangle-free graphs with l(G) <= 4 and rad(G) != 4, or rad(G) + l(G) <= 7
  (`WOWII133Summary.lean`, `P7Count.lean`).
- C4-free graphs: no induced P5 gives l(G) <= 2 (`P5Free.lean`), no induced P6 gives l(G) <= 3 (`P6Count.lean`, tight for Petersen);
  triangle-free C4-free graphs with no induced P7 have l(G) <= 3 (`P7Count.lean`).
- All proven WOWII 133 regions in one statement, real and floor form: `conjecture133_proved_cases`,
  `conjecture133_floor_proved_cases` (`WOWII133Summary.lean`).
- WOWII 72 for every connected graph whose neighbourhoods have independence number <= 3 (K_{1,4}-free), and when
  ecc_avg <= 2 lambda_max / 3 + 1 (`WOWII72.lean`). Caveat: the formal statement of WOWII 72 is
  reported false in general (published counterexamples with 19 and 31 vertices), so these are only partial cases.
- WOWII 84 under the extra hypothesis delta != 1 or rad <= 2 (`WOWII84.lean`).
WOWII 133 itself is NOT settled. See NOTES.md for details and the open cases.

Reproduce:
```
git clone https://github.com/google-deepmind/formal-conjectures fc && cd fc && git checkout 9097e2f90e66
lake exe cache get
cp ../lean/lakefile.toml.patched lakefile.toml   # adds the OpenMath lean_lib
mkdir -p OpenMath && cd ..
bash lean/verify.sh    # copies lean/OpenMath/*.lean into fc/OpenMath, builds, prints the axioms of the main theorems
```
