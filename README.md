# open-math

Attempts at open problems from google-deepmind/formal-conjectures, done on the Grok Bot box.
See NOTES.md. Lean files are in `lean/OpenMath/`. They import upstream formal-conjectures @ 9097e2f90e66.
Brute-force search code is in `search/`.

Main results (all machine-checked, axioms propext / Classical.choice / Quot.sound only, see `lean/axioms_output.txt`):
- WOWII 133 (upstream real form) for EVERY connected graph with l(G) <= 4 (any radius, any minimum degree):
  `conjecture133_of_l_le_four_all` (`WOWII133L4All.lean`). Radius 4 is
  `K4Centre.conjecture133_of_radius_four_l_le_four`; other radii are `P7TMain.conjecture133_of_l_le_four`
  (C4-free graphs with no induced P7 have l(G) <= 3, `P7TCount.lean`, certificate `P7TC_0.lean`..`P7TC_168.lean`).
  Everything with l(G) > 4 (and l(G) > rad(G) - 1) is still open, so the full conjecture stays OPEN.
- Greedy induced path: a C4-free graph with minimum degree d >= 3 has an induced path on d + 1 vertices
  (`GreedyPath.succ_le_path_of_minDegree`), so WOWII 133 (real form) holds whenever rad(G) + l(G) <= minDegree + 1
  (`GreedyPath.conjecture133_of_radius_add_l_le_minDegree_add_one`). First result valid for some l(G) > 4.
- Geodesic plus greedy: in a connected C4-free graph, two vertices at distance D >= 2 give an induced path on
  D + ceil(minDegree/2) vertices (`GreedyPath.dist_add_le_path`), so path >= rad + ceil(minDegree/2) when rad >= 2
  and WOWII 133 (real form) holds when rad >= 2 and l(G) <= ceil(minDegree/2)
  (`GreedyPath.conjecture133_of_l_le_half_minDegree`).
- Two-phase greedy: with dist(y, x) = D and 2 <= D <= minDegree, grow a geodesic at x to minDegree + 1 vertices and
  then at y, giving path >= minDegree + ceil(D/2) (`GreedyPath.minDegree_add_le_path`); from a centre,
  path >= minDegree + ceil(rad/2) when 2 <= rad <= minDegree, so WOWII 133 holds when l(G) <= minDegree - floor(rad/2)
  (`GreedyPath.conjecture133_of_l_le_minDegree_sub_half_radius`).
- Exchange argument: every C4-free graph with minimum degree d >= 3 has an induced path on d + 2 vertices
  (`GreedyPath.add_two_le_path`, tight for Petersen), so WOWII 133 holds when rad + l(G) <= minDegree + 2
  (`GreedyPath.conjecture133_of_radius_add_l_le_minDegree_add_two`).
- Core version: if some nonempty vertex set has every vertex with >= d >= 3 neighbours inside it (e.g. d =
  degeneracy), a C4-free graph has path >= d + 2 (`GreedyPath.add_two_le_path_of_core`, via
  `GreedyPath.path_induce_le`), so WOWII 133 holds when rad + l(G) <= d + 2
  (`GreedyPath.conjecture133_of_radius_add_l_le_core_add_two`).
- Diameter versions: path >= diam + ceil(delta/2) (`GreedyPath.diam_add_le_path`) and path >= delta +
  ceil(D/2) with D = min(diam, delta) >= 2 (`GreedyPath.minDegree_add_half_diam_le_path`), with the matching
  WOWII 133 corollaries (`GreedyPath.conjecture133_of_radius_add_l_le_diam_add_half_minDegree`,
  `GreedyPath.conjecture133_of_radius_add_l_le_minDegree_add_half_diam`). They replace rad by diam >= rad.
- Average degree: every graph has a nonempty vertex set where each vertex has >= avgdeg/2 neighbours inside
  (`GreedyPath.exists_dense_core`), so C4-free graphs have path >= floor(avgdeg/2) + 3 when avgdeg >= 4
  (`GreedyPath.add_two_le_path_of_avgDegree`) and WOWII 133 holds when rad + l <= floor(avgdeg/2) + 3
  (`GreedyPath.conjecture133_of_radius_add_l_le_half_avgDegree`). `GreedyPath.path_ge_of_core_bound` reduces
  any average-degree bound to a core (min-degree) bound.
- Statement audit (2026-11-28): the Lean statement matches DeLaVina's original wording; see search/conj/STATUS.md.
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
  (`conjecture133_of_K4`). The l <= 4 gap at rad = 4 reduces to "(K4) holds for C4-free graphs with rad = 4
  and no induced P8", now proven (`K4Centre.lean`, below).
- Sub-lemmas towards (K4) (`TwoGeodesics.lean`): in a C4-free graph, two shortest paths out of one vertex of
  lengths 4 and 3 (or 5 and 2) with different, non-adjacent first vertices and no cross edges between layers
  >= 2 give an induced P8; consequently a vertex carrying a (K4) configuration in a P8-free graph has
  eccentricity <= 5 (`eight_le_path_of_ecc6`), and for eccentricity 5 every second neighbour through a
  'good' neighbour is adjacent to the third vertex of the long shortest path.
- (K4) away from the centres (`K4Ecc5.lean`, `false_of_K4_ecc_ge_five`): in a connected C4-free graph with no
  induced P8 and every eccentricity >= 4, no vertex of eccentricity >= 5 carries a (K4) configuration. Proof:
  along a shortest path v x1 .. x5 every vertex is within distance 3 of x2, layer by layer from v, or an
  explicit induced P8 appears. So (K4) can only fail at a centre (eccentricity exactly 4 = radius).
- Centre case, partial (`K4Ecc4.lean`): along a shortest path v x1 x2 x3 y to a distance-4 vertex, a vertex z with
  d(x1, z) >= 4 at distance 3 from v forces a 6-cycle or 8-cycle through v (`adj_or_adj_of_far_x1_three`), and then
  a good leg v u w missing the end of the long induced path gives an induced P8 (`eight_le_path_of_hex_leg`,
  `eight_le_path_of_oct_leg`); at distance 4 only four chord patterns are possible (`chords_of_far_x1_four`).
- Centre case, closed (`K4Centre.lean`): `false_of_K4_ecc_four` (no (K4) configuration at an eccentricity-4
  vertex), hence `k4Prop_of_ecc_ge_four` ((K4) for connected C4-free P8-free graphs with every eccentricity >= 4)
  and `conjecture133_of_radius_four_l_le_four`. Cases: hexagon (`hex_false`, a vertex far from q), distance 4
  with x2 ~ q (`x2q_false`) or x3 ~ r (`x3r_false`), both using a vertex far from x2. Each step is an explicit
  induced P8 or C4. Proof outline from Gemini 4 Neon, every step checked in Lean.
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
WOWII 133 itself is NOT settled (open for l(G) > 4). See NOTES.md for details and the open cases.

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
