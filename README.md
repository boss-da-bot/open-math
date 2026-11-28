# open-math

Attempts at open problems from google-deepmind/formal-conjectures, done on the Grok Bot box.
See NOTES.md. Lean files are in `lean/OpenMath/`. They import upstream formal-conjectures @ 9097e2f90e66.
Brute-force search code is in `search/`.

Main results (all machine-checked, axioms propext / Classical.choice / Quot.sound only, see `lean/axioms_output.txt`):
- WOWII 133 (upstream real form) for every connected graph with l(G) <= 3, and with l(G) <= 4 when rad(G) != 4
  (`WOWII133L3.lean`, `P7TMain.lean`). Floor form: l(G) < 4, and l(G) < 5 when rad(G) != 4.
  This includes the slice rad(G) = 3 with l(G) <= 4. It follows from: C4-free graphs with no induced P7 have
  l(G) <= 3 (`P7TCount.lean`, certificate `P7TC_0.lean`..`P7TC_168.lean` + `P7TCore.lean`).
  Within l(G) <= 4, what remains open is 3 < l(G) <= 4 with rad(G) = 4 for C4-free graphs that have a vertex
  of degree <= 2. Everything with l(G) > 4 (and l(G) > rad(G) - 1) is also open.
  The full conjecture stays OPEN.
- C4-free, triangle-free graphs with minimum degree >= 3 and two vertices at distance >= 4 have an induced P8;
  C4-free graphs with minimum degree >= 3 and two vertices at distance >= 5 have an induced P8 (`Girth5P8.lean`).
  Consequence: WOWII 133 for triangle-free graphs with minimum degree >= 3 and l(G) <= 4 (every radius), floor
  form for l(G) < 5. Proof idea found with Gemini 4 Neon, checked in Lean.
- Triangles allowed: a C4-free graph with minimum degree >= 3 and a shortest path v0 v1 v2 v3 v4
  (dist(v0, v4) = 4) in which every triangle through v0 contains v1 has an induced P8 (`EndTriP8.lean`,
  a generated case analysis, see `search/endtri/`). Consequences: rad(G) >= 4, minimum degree >= 3 and one
  vertex in no triangle give an induced P8, so WOWII 133 holds for minimum degree >= 3, l(G) <= 4 and some
  vertex in no triangle (every radius; floor form for l(G) < 5).
- Any C4-free connected graph with minimum degree >= 3 and rad(G) >= 4 has an induced P8 (`RadFourP8.lean`,
  theorem `eight_le_path_of_rad4`, triangles allowed). It is a generated case analysis with distance labels
  to four centres (`RadFourBase.lean`, `RadFourC*.lean`, generators in `search/allTri/`). Consequence: WOWII 133
  holds for minimum degree >= 3 and l(G) <= 4 at every radius (`conjecture133_minDeg3_of_l_le_four`, floor
  form for l(G) < 5). Within rad(G) = 4, 3 < l(G) <= 4 it is still open when some vertex has degree <= 2.
- Reduction (`K4Reduction.lean`): call (K4) the condition "no vertex has 4 pairwise non-adjacent neighbours,
  each with two non-adjacent neighbours of its own". Every C4-free graph with (K4) has l(G) <= 3
  (`l_le_three_of_K4`, a discharging argument), so WOWII 133 holds for every connected graph with (K4)
  (`conjecture133_of_K4`). The remaining l <= 4 gap (rad = 4, 3 < l <= 4, a vertex of degree <= 2) is therefore
  exactly the open statement "(K4) holds for C4-free graphs with rad = 4 and no induced P8". It is checked
  on all such graphs up to 16 vertices but NOT proven.
- Sub-lemmas towards (K4) (`TwoGeodesics.lean`): in a C4-free graph, two shortest paths out of one vertex of
  lengths 4 and 3 (or 5 and 2) with different, non-adjacent first vertices and no cross edges between layers
  >= 2 give an induced P8; consequently a vertex carrying a (K4) configuration in a P8-free graph has
  eccentricity <= 5 (`eight_le_path_of_ecc6`), and for eccentricity 5 every second neighbour through a
  'good' neighbour is adjacent to the third vertex of the long shortest path.
- (K4) away from the centres (`K4Ecc5.lean`, `false_of_K4_ecc_ge_five`): in a connected C4-free graph with no
  induced P8 and every eccentricity >= 4, no vertex of eccentricity >= 5 carries a (K4) configuration. Proof:
  along a shortest path v x1 .. x5 every vertex is within distance 3 of x2, layer by layer from v, or an
  explicit induced P8 appears. So (K4) can only fail at a centre (eccentricity exactly 4 = radius); that
  case is still open.
- Centre case, partial (`K4Ecc4.lean`): along a shortest path v x1 x2 x3 y to a distance-4 vertex, a vertex z with
  d(x1, z) >= 4 at distance 3 from v forces a 6-cycle or 8-cycle through v (`adj_or_adj_of_far_x1_three`), and then
  a good leg v u w missing the end of the long induced path gives an induced P8 (`eight_le_path_of_hex_leg`,
  `eight_le_path_of_oct_leg`); at distance 4 only four chord patterns are possible (`chords_of_far_x1_four`).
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
