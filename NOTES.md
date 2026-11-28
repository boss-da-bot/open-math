# open-math: notes

Everything here ran on the Grok Bot box (`/workspace/open-math/`). It is independent of
lefttosolve.com: their public problem list (`GET /api/problems?kind=open`) was read once
to see candidates. No sign-up, no lease, no desk API calls, no PRs, and none of their
scripts were run. Problem statements come from the public repo
google-deepmind/formal-conjectures @ `9097e2f90e66` (Lean 4.33.1, Mathlib v4.33.1).

## Setup
- elan + Lean `v4.33.1`, formal-conjectures cloned to `fc/` at 9097e2f90e66, `lake exe cache get` (8690 files).
- Disk: 55 GB free before starting.
- `fc/lakefile.toml` gets an extra `[[lean_lib]] name = "OpenMath"` (copy in `lean/lakefile.toml.patched`), so the OpenMath files can import each other.
- Check a file: `cd fc && lake build FormalConjectures.WrittenOnTheWallII.GraphConjecture133 && lake env lean OpenMath/WOWII133.lean`
  (the files in `lean/OpenMath/` are copied into `fc/OpenMath/`).

## How the problem was picked
The "Written on the Wall II" (WOWII, Graffiti.pc) graph conjectures looked most attackable:
finite, combinatorial, and checkable by brute force on small graphs. At 9097e2f, 9 WOWII files
are marked `research open`: 40, 61, 72, 84, 96, 133, 189, 199, 372.

Exhaustive search over all connected graphs with n <= 9 (nauty geng, `search/check.py`),
for 40, 61, 72, 84, 96, 133, 189, 199: **no counterexamples** (`search/run89.log`).

Current status on DeLaVina's live list (uhd.edu `conjectures.json`, Nov 2026):
- 72: closed, counterexample. 96: closed, proven. (Both are still marked open in formal-conjectures at 9097e2f.)
- 84: "pending review". An AI-assisted proof was sent on Aug 6 2026. Oct 2026 preprints:
  J. J. Gebendorfer, "Induced trees in graphs with a cut vertex: A proof of WOWII Conjecture 84"
  (doi:10.13140/rg.2.2.23986.98245), and O. A. Mehta (OSF, doi:10.17605/osf.io/9rxs7).
- 372: the open case p(T)=2 is claimed by J. J. Gebendorfer, "Total domination and vertex covers of trees
  covered by two paths" (doi:10.13140/RG.2.2.25035.55849), which upstream formal-conjectures cites.
- 40: partial results, plus verification up to 11 vertices, by C. Ozols (doi:10.5281/zenodo.21778700).
- 133: still **open**. The slice rad = 3 with l <= 4 is now a Lean result (all graphs with l <= 4 and rad != 4,
  including triangles; see the 20:16 CET Nov 27 section below). Within l <= 4 the gap is 3 < l <= 4 with
  rad = 4 (now only for graphs with a vertex of degree <= 2, see Girth5P8, EndTriP8 and RadFourP8 below).
  l > 4 is open.
  There is a partial-results preprint, H. Chen, "Partial Results on the WOWII-133
  Graffiti Conjecture" (Zenodo doi:10.5281/zenodo.22054834, Aug 2026, fully AI-generated). It settles the C4 branch
  and floor(l) <= 2, and shows any minimal counterexample with floor(l)=3 has radius >= 4.

### First pick: WOWII 84 (tree(G) >= 2 rad(G) / delta(G))
I started on 84 before finding the Oct 2026 preprints. What was done:
- Math: delta >= 2 is easy (tree >= rad+1 >= 2rad/delta). rad <= 2 is easy (a leaf w plus a shortest path
  from w gives rad+2 >= 2rad vertices). By Chung's theorem (Erdős–Saks–Sós 1986, Thm 2.2,
  tree >= path >= 2rad-1), the only open case is delta = 1, where tree >= 2rad is needed.
- Computation (`search/c84.c`, `search/c84p.c`): no counterexample among all connected graphs
  with n <= 10 (11.7M), or among all graphs with a leaf and n = 11 (every 10-vertex connected graph
  plus a pendant at each vertex, ~2.9M with min degree 1 and rad >= 3). Random search with n = 10..18 on circulant-like and sparse
  graphs plus a pendant: ~4M candidates with rad >= 3, no counterexample.
- Lean, `lean/OpenMath/WOWII84.lean` (compiles, no sorry, standard axioms only):
  - `radius_toNat_add_one_le_tree`: rad + 1 <= tree
  - `radius_toNat_add_two_le_tree_of_leaf`: a vertex of degree 1 and rad >= 2 give rad + 2 <= tree
  - `conjecture84_of_two_le_minDegree`, `conjecture84_of_radius_le_two`
  - `conjecture84_of_minDegree_ne_one_or_radius_le_two`: the upstream statement under the extra hypothesis
    (delta != 1 or rad <= 2)
- Since 84 is claimed solved (pending review), I switched problems as instructed.

### 372 (checked, not pursued)
WOWII's own note says p(T) >= 3 follows from gamma_t >= (2/3)(vc+1), so only p(T) = 2 is left: tau <= gamma_t.
Trees with p(T) <= 2 are two paths joined by one edge. I checked all of them with n <= 40
(`search/t372.py`): no counterexample. Then I found the Gebendorfer preprint claiming this case,
so I dropped it.

## Main target: WOWII 133 (open)
Statement (upstream at 9097e2f; real-valued l, no floor; newer upstream main uses floor(l), which is weaker):
for connected G, `rad(G) + l(G)^{cC4(G)} <= path(G)`, where path = order of the longest induced path,
l(G) = average over v of alpha(G[N(v)]), and cC4 = 1 if G is C4-free, else 0.

Literature: open (DeLaVina's list, Nov 2026). Chen's 2026 partial results are above.

Approach:
1. Brute force n <= 9: no counterexample. DeLaVina says any counterexample has n >= 11.
2. C4 branch: needs only rad + 1 <= path, i.e. a shortest path from any vertex to a farthest vertex,
   which is an induced path with ecc+1 >= rad+1 vertices.
3. C4-free branch: path >= diam + 1 settles l <= diam - rad + 1. That covers l <= 1, and l <= 2 for
   graphs that are not self-centred.
4. Ideas tried and not finished: Chung's 2r-1 induced-path theorem would give l <= rad - 1, but formalizing
   it (induction over induced subgraphs) is too much for this session. A greedy extension in C4-free graphs
   (each earlier path vertex blocks at most one neighbour of the current end) gives path >= delta, but that doesn't
   combine with rad.

Lean results, `lean/OpenMath/WOWII133.lean` (compiles, no sorry, `#print axioms` = propext, Classical.choice, Quot.sound):
- `isInducedPath_support_of_length_eq_dist`: the support of a shortest walk is an induced path (upstream `isInducedPath`)
- `dist_add_one_le_path`, `diam_add_one_le_path`, `radius_toNat_add_one_le_path`
- `conjecture133_of_hasC4`: the upstream statement for every connected graph containing a C4
- `conjecture133_of_l_le_diam_sub_radius_add_one`: the upstream statement when l(G) <= diam - rad + 1
- `conjecture133_of_l_le_one`: the upstream statement when l(G) <= 1

**Outcome: partial results only. Conjecture 133 is NOT proved or disproved here.** The C4 branch is a
known easy case, also settled on paper by Chen. The new part is the Lean formalization against the exact
upstream definitions.

## Overnight session (Nov 27, from 00:21 CET)

### Chung's theorem, formalized (`lean/OpenMath/Chung.lean`)
`OpenMath.Chung.two_mul_radius_le_path_add_one : G.Connected → 2 * G.radius.toNat ≤ path G + 1`
This is Erdős–Saks–Sós 1986 Thm 2.2 (proof by F. Chung), checked against the upstream `path` definition.
Proof route:
- Lemma 4 of "Induced paths in twin-free graphs" (EJC 15, N17): given a shortest v0–vt walk of length
  t ≥ 2 and z with d(v0,z) ≤ t-1 and d(v2,z) ≥ t, there is an induced path on ≥ 2t-1 vertices.
- Strong induction on |V|, deleting a vertex farthest from some vertex (never a cut vertex).
Axioms: propext, Classical.choice, Quot.sound.

### WOWII 133, extended
- `conjecture133_of_l_le_radius_sub_one`: holds when l(G) ≤ rad(G) - 1 (uses Chung).
- `radius_add_two_le_path_of_C4free`: C4-free and l(G) > 1 imply path ≥ rad + 2.
  The cases: rad ≥ 3 uses Chung, diam > rad uses a geodesic, rad = diam = 1 is complete so l ≤ 1, and
  rad = diam = 2 uses a new elementary lemma `exists_IP_four`: a C4-free graph where non-adjacent
  vertices share a neighbour and no vertex dominates has an induced P4.
- **`conjecture133_of_l_le_two`**: the pinned upstream (real-valued) statement holds whenever l(G) ≤ 2.
- **`conjecture133_floor_of_l_lt_three`**: the floor form (newer upstream main) holds whenever l(G) < 3.
  On paper this matches what Chen's preprint claims for floor(l) ≤ 2; here it is machine-checked.
- Still open: l(G) > 2 (real form) or l(G) ≥ 3 (floor form), C4-free graphs.

### New lemma: C4-free + induced-P5-free implies l(G) <= 2 (`lean/OpenMath/P5Free.lean`)
- **`OpenMath.P5Free.l_le_two`**: if G has no C4 subgraph and no induced path on 5 vertices, then
  sum_v alpha(G[N(v)]) <= 2|V|, i.e. l(G) <= 2. This is tight: C5 has l = 2.
  Proof by strong induction on a vertex subset S, with the independence numbers of N(v) ∩ S:
  - If G[S] contains an induced C5, no other vertex of S is adjacent to it, since that would give a C4 or an
    induced P5. Each cycle vertex then contributes <= 2, and the 5 cycle vertices are removed.
  - Otherwise let p1 be an endpoint of a longest induced path p1..pk (k <= 4) in G[S]. Every neighbour of p1
    other than p2 is adjacent to p2; otherwise there would be a longer path, a C4 or an induced C5. Also p1
    and p2 have at most one common neighbour. Deleting p1 lowers the sum by <= 2: the swap lemma
    `A_erase_le_swap` handles the triangle case.
- Corollary `five_le_path`: C4-free and l(G) > 2 imply path(G) >= 5.
- **`conjecture133_of_l_le_three`**: WOWII 133 (real form) holds whenever l(G) <= 3 and rad(G) != 3.
  - rad <= 2 is covered by `five_le_path`, and rad >= 4 by Chung (2 rad - 1 >= rad + 3).
- **`conjecture133_floor_of_l_lt_four`**: the floor form holds whenever l(G) < 4 and rad(G) != 3.
- The remaining gap for l in (2,3]: C4-free graphs with rad = 3, where an induced P6 is needed.
  - Data (all C4-free connected graphs with n <= 13): r = 3 with path = 5 occurs only for C6 (l = 2).
- The same data, C4-free with n <= 13, suggests the stronger statement path >= l + 2. Petersen is tight: l = 3, path = 5.

### WOWII 84: note on the Mehta OSF preprint (osf.io/9rxs7, paper.tex)
Its δ = 1 "Case 2b" is not a valid proof. It applies ESS to G − L, which has radius R' ≥ R − 1, and that gives
an induced tree of ≥ 2R − 3 vertices, not the 2R − 2 it claims. The tree also need not contain p, so the leaf L
cannot always be attached. The Gebendorfer preprint (ResearchGate) could not be downloaded, so I have
not checked it.

### Radius 3 closed: WOWII 133 holds for all l(G) <= 3 (`P6Free*.lean`, `WOWII133L3.lean`)
- **`OpenMath.P6Free.six_le_path`**: a connected C4-free graph with rad >= 3 and l > 2 has an induced P6.
  Proof outline:
  1. Assume P6-free. Chung gives an induced P5. rad >= 3 means every vertex has a vertex at distance exactly 3.
  2. **Step A** (`P6FreeCore.lean`, `stepA_core`) shows these force an induced C6. It is a computer-found case
     analysis with 3 rounds. Each round picks a vertex c that is within distance 2 of all named vertices,
     takes a geodesic c-A-B-z to a vertex at distance 3, and splits on identifications and adjacencies. Every
     leaf is a C4, an induced P6, an induced C6, or a distance contradiction.
     - The tree was found by `search/multi.py` (267 leaves).
     - The Lean proof (about 1200 lines) is generated by `search/genlean.py` and checked by Lean, so the generator
       is not trusted.
  3. **Step B** (`IC6.attach`): a vertex outside an induced C6 that is adjacent to it is adjacent to exactly one
     antipodal pair.
  4. **Step C** (`IC6.dist_le_two`): if any such vertex exists, some cycle vertex has eccentricity <= 2, so
     rad <= 2.
  5. Hence G = C6, every degree is <= 2, and l <= 2.
- **`OpenMath.WOWII133L3.conjecture133_of_l_le_three`**: the upstream real-valued WOWII 133 holds for EVERY
  connected graph with l(G) <= 3.
- **`OpenMath.WOWII133L3.conjecture133_floor_of_l_lt_four`**: the floor form holds for every connected graph
  with l(G) < 4. This machine-checks the floor(l) = 3 case that Chen's preprint claims on paper.
- Still open after this step: l(G) > 3, C4-free.

### New lemma: C4-free + induced-P6-free implies l(G) <= 3 (`P6Core.lean`, `P6Count.lean`)
- **`OpenMath.P6Count.l_le_three`**: if G has no C4 subgraph and no induced P6, then
  sum_v alpha(G[N(v)]) <= 3|V|. The Petersen graph (l = 3, longest induced path 5) shows it is tight.
- Proof: strong induction on a vertex set S, as in P5Free. A vertex s of S is *cheap* if deleting it lowers
  the sum by at most 3:
  - s has at most one S-neighbour (cost <= 2), or
  - s is in a triangle s a b and has at most one more S-neighbour (cost <= 3; a and b lose nothing,
    by the swap lemma), or
  - s is in two triangles and has no other S-neighbour (cost <= 2).
- If no vertex is cheap, two generated case analyses finish the job (`search/corelemma/coregen.py`,
  output checked by Lean):
  - `core_tri` (720 search nodes, about 1300 lines): G[S] has no triangle.
  - `core_A4` (64 nodes): no vertex of S has 4 pairwise non-adjacent S-neighbours, so every A <= 3.
  The explorer only adds a vertex when a "not cheap" hypothesis forces a new neighbour, and splits on
  adjacencies. Every leaf is a C4, an induced P6, or (in `core_A4`) a triangle.
- Data that guided it (`search/core.c`, `search/core2.c`): among connected C4-free P6-free graphs with
  n <= 15, the only ones without a cheap vertex are induced subgraphs of the Petersen graph.
- Corollary `six_le_path_of_three_lt_l`: C4-free and l(G) > 3 imply path(G) >= 6.

### WOWII 133 for l(G) <= 4 outside radius 3 and 4 (`WOWII133L4.lean`)
- **`OpenMath.WOWII133L4.conjecture133_of_l_le_four`**: the upstream real-valued statement holds for every
  connected graph with l(G) <= 4 and rad(G) not in {3, 4}.
  - rad <= 2 uses `six_le_path_of_three_lt_l`, rad >= 5 uses Chung (2 rad - 1 >= rad + 4).
- **`OpenMath.WOWII133L4.conjecture133_floor_of_l_lt_five`**: the floor form, l(G) < 5, same radius condition.
- Still open for l in (3, 4]: rad = 3 needs an induced P7, rad = 4 needs an induced P8.
  - Data: for C4-free graphs, no l > 3 with path <= 7 was found (all C4-free graphs n <= 13; C4-free
    with e >= 3n/2 + 1 for n = 14, 15).
  - rad 4 with path 7 is rare: C8 and C6 with a pendant at every vertex (n <= 12), both l = 2.
  - C4-free P7-free graphs have more "core" graphs (`search/core7.c`, `core7b.c`), including one on 11
    vertices with a vertex of A = 4, so the same method needs a stronger reduction there.

### Triangle-free graphs: no induced P7 gives l(G) <= 3 (`P7Core.lean`, `P7Count.lean`)
- **`OpenMath.P7Count.l_le_three_of_P7`**: a triangle-free C4-free graph (girth >= 5) with no induced P7
  has l(G) <= 3. For triangle-free graphs l(G) is the average degree.
- Same induction; the cheap configurations are a vertex of S-degree <= 1, and two adjacent vertices of
  S-degree exactly 2 (deleting both costs <= 6). The core lemma `core7_A4` (generated by
  `search/corelemma/coregen7.py`, 3217 search nodes, about 5900 lines, about 2 min to check) says a
  vertex of a core has no 4 independent S-neighbours.
- **`conjecture133_triangleFree_of_l_le_four`**: WOWII 133 (real form) for connected triangle-free graphs
  with l(G) <= 4 and rad(G) != 4 (floor form: l(G) < 5).
- With triangles the method breaks down: C4-free P7-free graphs have a non-cheap 11-vertex graph with a
  triangle and a vertex of A = 4 (graph6 `J??E@egTG]?`, l = 29/11). The explorer also blows up around
  vertices lying in several triangles.

### Combined ranges (`WOWII133Summary.lean`)
- `conjecture133_of_radius_add_l_le_six`: WOWII 133 for every connected graph with rad(G) + l(G) <= 6.
- `conjecture133_triangleFree_of_radius_add_l_le_seven`: every connected triangle-free graph with
  rad(G) + l(G) <= 7.
- Together with Chung (`conjecture133_of_l_le_radius_sub_one`, l <= rad - 1) the open region for
  C4-free graphs is: l > 3, rad >= 3, l > rad - 1, rad + l > 6.

### Comparison with H. Chen, "Partial Results on the WOWII-133 Graffiti Conjecture" (Zenodo 22054834, Aug 2026)
Read from the PDF (fully AI-generated; nothing in it is formalized; floor form throughout). Chen's own status table:
- closed: the C4 branch; C4-free floor(l) <= 1 and = 2; floor(l) = 3 when every a-value is >= 2; floor(l) = 3
  with rad = 2.
- floor(l) = 3, rad = 3: closed only "for a minimum-order counterexample" (rigidity lemma for induced C6
  in C4-free P6-free graphs).
- floor(l) = 3, rad >= 4: listed as OPEN (reduced to their Problem 6.6). Chen does not use Chung's theorem:
  "path >= 2 rad - 1" appears only as an unproved auxiliary claim A1, checked for n <= 10.
- floor(l) >= 4: open, conditional partial results only. Theorem 6.7: C4-free, diam = 2, l > 3 gives path >= 6.
- Problem 6.6 (C4-free, diam D, l > 3 implies path >= D + 4) is open at D = 3, and they show local
  extension arguments cannot reach it.

What is on paper in Chen and machine-checked here: the C4 branch, floor(l) <= 2, the rad-2 and rad-3 layers
of floor(l) = 3 (our rad-3 proof is a different, computer-generated case analysis; our Step B is their
rigidity lemma).

What is new here compared with Chen:
- Chung / Erdős–Saks–Sós path >= 2 rad - 1, formalized. This closes their open rad >= 4 slice of floor(l) = 3,
  so floor(l) = 3 is now settled outright (all radii, no minimality assumption), and machine-checked.
- The real-valued form (the pinned upstream statement, which is stronger than the floor form) for l <= 3.
- C4-free + no induced P6 implies l <= 3. Hence C4-free and l > 3 give path >= 6 for ANY diameter
  (Chen's Theorem 6.7 is the diameter-2 case).
- WOWII 133 for l <= 4 (real) / l < 5 (floor) whenever rad is not 3 or 4, and whenever rad + l <= 6. This is
  inside Chen's open band floor(l) >= 4.
- Triangle-free: no induced P7 implies l <= 3; WOWII 133 for l <= 4 with rad != 4, and for rad + l <= 7.
Not reproduced: Chen's negative results and their conditional floor(l) >= 4 results.

### Exhaustive search, n = 10 and n = 11
`search/wow.c` (C, checked against `search/check.py` on all n = 6 graphs) checks 40, 61, 133, 189 and 199
on every connected graph. n = 10: 11,716,571 graphs, no counterexample to any of them.
n = 11 (61, 133, 189, 199; 40 skipped for speed): 1,006,700,565 connected graphs, no counterexample.

### WOWII 133, C4-free search for n = 14, 15, 16 (17 running)
Only C4-free graphs with l > 3 are left, and l > 3 needs average degree > 3, so `search/run133.sh` checks
all connected C4-free graphs with e >= floor(3n/2) + 1 (`nauty-geng -cf`, `search/t133.c`).
n = 14: 607,356 graphs; n = 15: 21,417,369 graphs; n = 16: 311,858,283 graphs. No counterexample. The logs also give max l per (rad, path).

## Axioms
See `lean/axioms_output.txt`.

## Umbrella theorem (02:30 CET)
`OpenMath.WOWII133Summary.conjecture133_proved_cases`: one statement combining every proven region
(hasC4, l<=3, l<=4 with rad not in {3,4}, rad+l<=6, l<=rad-1, triangle-free with rad+l<=7 or l<=4 with rad!=4).
Clean axioms. lean/axioms_output.txt refreshed from a full verify.sh run (0 errors, 0 sorry).

## Rad 3/4 attack, 02:30-02:50 CET (no new theorem; data and negative results)
- Counting identity behind everything: in a C4-free graph sum_v A(v) = 2e - 3T, so deleting a vertex set D lowers
  the sum by 2e(D) - 3T(D) (edges/triangles touching D). l <= 3 iff 2e - 3T <= 3n.
- `search/tri/core3.c`: C4-free, P7-free, connected, min degree >= 2 graphs with no "cheap" connected set of size <= 3
  (cost <= 3|D|). Results (`search/tri/core3_*.log`):
  - n = 11..16: **zero** such graphs (n=16: 369,575,341 graphs checked; n=15: 25,757,799).
  - With sets of size <= 2 only, the 11-vertex J (`J??E@egTG]?`) survives; it dies to the 3-set {x, a, b}: x of degree 4
    in one triangle, a, b its two degree-2 non-triangle neighbours (cost 12 - 3 = 9).
  - Consequence: a smallest C4-free P7-free graph with l > 3 (if any) has at least 17 vertices.
- Generator attempt `search/corelemma/coregen7t.py` (rules NC1..NC4 plus the new 3-set rule NC5, start from a vertex with
  4 independent neighbours, or from a triangle; also a variant assuming every vertex is in at most one triangle):
  the case analysis does not close within 22 explored vertices (windmill-like local structures keep growing without an
  induced P7). So the vertex-local core method does not extend to C4-free graphs with triangles in this form.
- **Negative result for rad 4**: girth-5 graphs without an induced P8 can have l > 3. Example `L??E@agXAoQ_Bo`
  (13 vertices, 20 edges, girth 5, degrees 3^12 4^1, l = 40/13, longest induced path 7, rad 2). So "no induced P8
  implies l <= 3" is false even for girth >= 5; any proof of the rad-4 slice must use the radius, not just l.
  (This is why the earlier girth-5 P8 explorer could not terminate.) Triangle-free C4-free P8-free cores up to
  n = 17 were listed with `core3 2 8`; this graph is the only one with f = 2e - 3n > 0 found.
- Simulated annealing (`search/anneal/sa_p7.log`): C4-free graphs with longest induced path <= 6, maximizing
  sum A - 3n: best found is negative for every n in 12..32 (best -2 at n = 12), consistent with the P7 lemma.

## Floor-form umbrella (03:00 CET)
`OpenMath.WOWII133Summary.conjecture133_floor_proved_cases` (plus helper `floor_of_real`: the real form implies the
floor form). Regions: hasC4, l < 4, l < 5 with rad not in {3,4}, rad + l <= 6, l <= rad - 1, triangle-free with
rad + l <= 7 or l < 5 with rad != 4. Clean axioms.

## WOWII 72: easy partial results (`WOWII72.lean`, 02:55 CET)
Conjecture: tree(G) >= ceil(ecc_avg(G) + lambda_max / 3), lambda(v) = independence number of N(v).
- `averageEccentricity_le_tree_sub_one`: ecc_avg <= tree - 1 (shortest path to a farthest vertex is an induced tree).
- **`conjecture72_of_maxL_le_three`**: WOWII 72 holds for every connected graph with lambda_max <= 3, i.e. every
  connected K_{1,4}-free graph (claw-free graphs included).
- `conjecture72_of_avg_le`: holds when ecc_avg <= 2 lambda_max / 3 + 1 (star bound tree >= lambda_max + 1, which is
  already in formal-conjectures as `indepNeighborsCard_add_one_le_largestInducedTreeSize`).
- `conjecture72_of_maxL_le_three_or_avg_le`: the disjunction. All clean axioms.
These are elementary; the open part is lambda_max >= 4 with large average eccentricity.
- **Caveat found after writing this (literature check, 03:00 CET):** the formal-conjectures reading of WOWII 72
  (L/3 inside the ceiling, as pinned upstream) is reported FALSE: J. J. Gebendorfer (manuscript, 28 Oct 2026) gives a
  31-vertex counterexample, and an AI-assisted project reported a 19-vertex one on 26 Nov 2026 (tree = 5,
  bound ceil(70/19 + 4/3) = 6; lambda_max = 4), per aiproofwatch.com. The weaker reading ceil((A + L)/3) <= tree
  follows from the same two observations (VibeMathed, Aug 2026). So our WOWII 72 results are only correct special
  cases of a statement that fails in general (the counterexamples have lambda_max = 4 and ecc_avg > 2 lambda_max/3 + 1,
  consistent with our hypotheses). Not new mathematics; kept as machine-checked boundary cases.

## Girth >= 5 search for WOWII 133 (`search/run_tf.sh`, logs `search/tf133_*.log`)
Connected triangle-free C4-free graphs with 2e > 3n (needed for l > 3), via `geng -ctf`:
- n = 16: 155,159 graphs, rad 2 and 3 only, no counterexample.
- n = 17: 9,740,930 graphs, no counterexample. First rad-4 examples with l > 3 appear (l = 52/17); their longest
  induced path is 10 to 12, far above the needed 8.
- n = 18: 136,752,711 graphs, no counterexample; rad-4 graphs with l > 3 have longest induced path 9 to 14 (needed 8).
- n = 19 stopped at 04:00 CET (would not finish overnight).

## Reduction with triangles (`P7TCount.lean`, 03:15 CET)
`OpenMath.P7TCount.sum_A_le_three_of_core`: for C4-free graphs, sum_v A(S, v) <= 3|S| follows from a core lemma
"if no configuration NC1..NC5 is cheap in S then every A(S, v) <= 3". NC5 is the new 3-vertex rule found from the
11-vertex graph J (delete a, b, w at cost 4 + 4 + 1). Clean axioms. With the core lemma for P7-free graphs this would
give "C4-free + no induced P7 implies l <= 3" and close the rad-3 slice of WOWII 133; the data (`core3`, n <= 16) says
the core lemma holds for all graphs up to 16 vertices, but the generated case analysis does not close yet
(`search/corelemma/coregen7t*.py`, runs `t60.err`, `tt60.err`).
- 04:05 CET: added lemma splitting to the generator (`coregen7t_split.py`: every 6 new vertices the subtree becomes a
  separate theorem whose hypotheses are the explored facts). Validated on the triangle-free core: the split version
  (85 theorems, 6388 lines) checks cleanly in under 2 minutes. The triangle core run (`t60split.err`) is in progress;
  a Knuth random-probe estimate puts its tree at roughly 1e5 to 3e5 nodes (`probe_*.err`).
- 04:15 CET: bitmask `find_bad` plus PyPy (`coregen7t_fast.py`) is about 17x faster on shallow nodes; the run passed
  112k nodes but its deepest branches now reach 40 explored vertices, where each node is slow.
- 04:26 CET: fast run at 236k nodes, no depth failure yet (MAXV 60).
- 04:40 CET: pypy fast generator at 296k nodes (no failures); splitfiles.py added to chain the output into several Lean modules.
- 05:22 CET: fast generator at 482k nodes, still running, no failures (box tools were unreachable ~04:58 to 05:22).
- 05:22 CET: fast generator FINISHED with no failure: 485,545 nodes, 829,179 lines, 1,672 sub-lemmas + core7t_A4
  (sha256 of body 0e6e878c...8759, stored as search/corelemma/core7t_A4.body.gz). Split by splitdag.py into 73 modules
  (P7TC_k, imports only the chunks they use) + P7TCore; lake build started 05:35 CET. The n=17 C4-free search (t133) is
  paused with SIGSTOP to free cores. Not yet a Lean result until the build is clean.
- 05:55 CET: lake build of 73 x 12k-line modules hit the OOM killer (each lean process grows past 4 GB). Re-split into
  169 modules of <= 5000 lines (biggest single lemmas 18-23k lines) and compile with search/corelemma/buildchunks.py,
  a memory-weighted scheduler (budget 3.5, weight max(1, lines/5000)) that writes .olean files directly via
  `lake env lean -o`. A 5000-line module takes ~2 min and ~4-5 GB; full build estimate ~3 h (finishing after 07:30).
  Progress log: /tmp/p7tc_sched.log, per-module logs /tmp/p7tc_logs. t133 n=17 search resumed (SIGCONT).
- 06:12 CET: certificate build 11/170 modules OK, 0 failures (~1 module per 2 min overall; full build ETA around 11:00-12:00 CET). finish_p7t.sh waits for it and then compiles P7TMain, writing /tmp/p7tmain.log.
- 06:30 CET: certificate build 30/170 modules OK, 0 failures.

## Final status of the overnight run (06:55 CET, Nov 27)
- WOWII 133 remains OPEN. Proved in Lean (clean axioms, no sorry): see `conjecture133_proved_cases` and
  `conjecture133_floor_proved_cases` in `WOWII133Summary.lean`.
- Rad 3 slice (3 < l <= 4, rad = 3, triangles allowed): the counting reduction `P7TCount.lean` is clean and the
  generated core certificate exists (485,545 nodes, 1,672 lemmas, 829k lines, `search/corelemma/core7t_A4.body.gz`).
  It is NOT yet a Lean result: at 06:53 CET 48/170 modules had compiled with 0 failures. The build
  (`buildchunks.py 3.5`, logs in /tmp/p7tc_sched.log, /tmp/p7tc_logs) and `finish_p7t.sh` (compiles P7TMain,
  writes /tmp/p7tmain.log) were left running and stop on their own, expected around 09:00-10:00 CET. Nothing is
  committed automatically. To finish: if /tmp/p7tmain.log shows only the three standard axioms, regenerate the
  modules with splitdag.py into lean/OpenMath, copy P7TMain.lean.tmpl to lean/OpenMath/P7TMain.lean, add to
  verify.sh (the build needs <= 3 lean processes at a time, about 4-5 GB each) and commit.
- Rad 4 slice (3 < l <= 4, rad = 4) has no approach yet: an induced-P8-free lemma is false (girth-5 example
  L??E@agXAoQ_Bo with l = 40/13), so it must use the radius.
- The C4-free n=17 WOWII 133 search (t133, started 01:41) was stopped at 06:55 unfinished; it printed nothing
  (no counterexample in the part it covered, but n=17 is not complete).

## Rad 3 slice is a Lean result (20:16 CET, Nov 27)
The overnight certificate build finished at 20:16 CET, Nov 27: all 170 modules (`P7TC_0`..`P7TC_168`
+ `P7TCore`) compiled with 0 failures (`/tmp/p7tc_sched.log`). `finish_p7t.sh` then compiled
`P7TMain` (`/tmp/p7tmain.log`). `#print axioms` for `core7t_A4`, `l_le_three_of_P7'`,
`conjecture133_of_l_le_four`, and `conjecture133_floor_of_l_lt_five` is only propext,
Classical.choice, and Quot.sound. No sorry.

So WOWII conjecture 133 is now proved in Lean for every connected graph with `l <= 4` and `rad != 4`
(this includes the slice rad = 3, l <= 4, with triangles allowed; l > 4 is still open). It follows
from: every C4-free graph with no induced P7 has `l <= 3` (`P7TCount.lean` + the certificate). The sources in `lean/OpenMath/` were
regenerated with `splitdag.py` (maxlines 5000) from `search/corelemma/core7t_A4.body.gz` (body sha256
0e6e878cc4dcb71f88e8c8ae8b7d0ca479f81c9752cba58af18da6a08c968759) and are identical to the modules
that compiled. `P7TMain.lean` is the checked-in template. `WOWII133Summary.lean` now includes this
case. `lean/verify.sh` builds the certificate with `buildchunks.py` at budget 3.5 (at most about 3
lean processes, 4-5 GB each). To regenerate the modules: `bash search/corelemma/regen_p7t.sh`.

Still OPEN: the full conjecture, including everything with `l > 4`, and within `l <= 4` the slice
`3 < l <= 4`, `rad = 4`. An
induced-P8-free lemma is false for that slice (girth-5 example L??E@agXAoQ_Bo with l = 40/13), so
any proof has to use the radius.

## Girth5P8: rad 4 slice for triangle-free graphs with min degree >= 3 (Nov 28)
`lean/OpenMath/Girth5P8.lean`, axioms propext / Classical.choice / Quot.sound only, no sorry:
- `eight_le_path_of_girth5`: G connected, C4-free, triangle-free, min degree >= 3, dist(u, w) >= 4
  gives an induced P8 (path >= 8).
- `eight_le_path_of_dist_five`: G connected, C4-free (triangles allowed), min degree >= 3,
  dist(u, w) >= 5 gives path >= 8.
- `conjecture133_triangleFree_rad4`: WOWII 133 for triangle-free graphs with min degree >= 3, l <= 4, rad = 4.
`WOWII133Summary.lean` adds `conjecture133_triangleFree_minDeg3_of_l_le_four` (every radius) and the floor
version for l < 5, and both umbrella theorems got a new disjunct.
Proof idea: Gemini 4 Neon (geodesic q0..q4, two extra neighbours of each end, two cases), checked by hand and
then in Lean. The induced-P8 statement for exactly 8 vertices is `IP_eight` (generated by
`search/girth5/gen_ip8.py`). Still open in the rad 4, 3 < l <= 4 slice: C4-free graphs with a triangle at
distance 4 or a vertex of degree <= 2.

## EndTriP8: rad 4 slice when some vertex is in no triangle (Nov 28)
`lean/OpenMath/EndTriP8.lean`, axioms propext / Classical.choice / Quot.sound only, no sorry, about 70 s to check:
- `eight_le_path_of_endTri`: C4-free, min degree >= 3, path v0 v1 v2 v3 v4 with dist(v0, v4) = 4, every
  triangle through v0 contains v1 => induced P8 (triangles elsewhere allowed).
- `eight_le_path_of_noTri_vertex`, `eight_le_path_of_rad4_noTri`: a vertex in no triangle with a vertex at
  distance >= 4 (in particular any vertex when rad >= 4) => induced P8.
- `conjecture133_rad4_of_noTri_vertex`, and in `WOWII133Summary.lean`
  `conjecture133_minDeg3_noTriVertex_of_l_le_four` (every radius) and the floor version for l < 5; both
  umbrella theorems got a new disjunct.
How: an exhaustive "reveal game" (search/conj/game_ord3.py with ENDTF=4, depth 7): repeatedly take a vertex
with fewer than 3 known neighbours, add a new neighbour, split on its adjacency to every known vertex.
search/endtri/gen_endtri.py turns the winning strategy into Lean (77 reveals, 292 P8 leaves, 865 C4
closures, 44 triangle closures, 222 distance closures). The same lemma was also found by an independent C
search (search/conj/gamec4.c). The idea of looking at the end triangles came from Gemini 4 Neon (r8_g4).
Still open in rad 4, 3 < l <= 4: a vertex of degree <= 2, or every vertex in a triangle. Gemini's analysis
of the all-triangle case suggests also using rad >= 4 at the middle vertex q2 (a second geodesic).

## RadFourP8: rad >= 4 and min degree >= 3 give an induced P8 (Nov 28)
`lean/OpenMath/RadFourP8.lean` (+ `RadFourBase.lean` and the generated chain `RadFourC*.lean`), axioms
propext / Classical.choice / Quot.sound only, no sorry:
- `eight_le_path_of_labels`: diameter <= 4, geodesic v0..v4, v5 at distance 4 from v2 => induced P8.
- `eight_le_path_of_rad4`: connected, C4-free, min degree >= 3, rad >= 4 => induced P8 (triangles allowed).
- `conjecture133_rad4_minDeg3`; in `WOWII133Summary.lean` `conjecture133_minDeg3_of_l_le_four` (every radius)
  and `conjecture133_floor_minDeg3_of_l_lt_five`; both umbrella theorems got a new disjunct.
How: a multi-centre reveal game (search/allTri/gameK.py). Centres q0, q4, q2 and r with dist(q2, r) = 4;
every revealed vertex carries its true distances to the four centres (capped at 4, since distance 5 already
gives a P8 by Girth5P8). Moves: give a vertex with fewer than 3 known neighbours a new neighbour, or give a
vertex at label d > 0 with no known neighbour at label d - 1 its parent. The game wins all 25 initial
distance patterns at depth 4 with no triangle assumptions. An independent brute-force checker
(search/allTri/check2.py) confirmed the 25 states. search/allTri/gen_rad4.py turns the greedy strategy
(search/allTri/greedy.py) into one Lean lemma per strategy node, split into files of <= 300 KB by gen_split.py.
Still open in rad 4, 3 < l <= 4: a vertex of degree <= 2. l > 4 is open.
