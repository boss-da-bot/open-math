# open-math

Attempts at open problems from google-deepmind/formal-conjectures, done on the Grok Bot box.
See NOTES.md. Lean files are in `lean/OpenMath/`. They import upstream formal-conjectures @ 9097e2f90e66.
Brute-force search code is in `search/`.

Main results (all machine-checked, axioms propext / Classical.choice / Quot.sound only, see `lean/axioms_output.txt`):
- WOWII 133 (upstream real form) for every connected graph with l(G) <= 3, and with l(G) <= 4 when rad(G) != 4
  (`WOWII133L3.lean`, `P7TMain.lean`). Floor form: l(G) < 4, and l(G) < 5 when rad(G) != 4.
  This includes the slice rad(G) = 3 with l(G) <= 4. It follows from: C4-free graphs with no induced P7 have
  l(G) <= 3 (`P7TCount.lean`, certificate `P7TC_0.lean`..`P7TC_168.lean` + `P7TCore.lean`).
  Within l(G) <= 4, what remains open is 3 < l(G) <= 4 with rad(G) = 4 for C4-free graphs that have a triangle
  or a vertex of degree <= 2. Everything with l(G) > 4 (and l(G) > rad(G) - 1) is also open.
  The full conjecture stays OPEN.
- C4-free, triangle-free graphs with minimum degree >= 3 and two vertices at distance >= 4 have an induced P8;
  C4-free graphs with minimum degree >= 3 and two vertices at distance >= 5 have an induced P8 (`Girth5P8.lean`).
  Consequence: WOWII 133 for triangle-free graphs with minimum degree >= 3 and l(G) <= 4 (every radius), floor
  form for l(G) < 5. Proof idea found with Gemini 4 Neon, checked in Lean.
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

The P7T certificate (P7TC_0..168 + P7TCore, about 829k lines) must be built with at most 3 lean processes at a
time, about 4-5 GB each. `lean/verify.sh` uses `search/corelemma/buildchunks.py` for that. A default
`lake build OpenMath` can run out of memory. To regenerate the modules from the compressed certificate:
`bash search/corelemma/regen_p7t.sh`.
