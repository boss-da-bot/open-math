# Adversarial review of S8 (G5 for average degree <= 8), 2026-11-30

Scope: (1) the reduction s8_reduction.md (S8 <= L0..L4), (2) the local SAT encodings and certificates of L0..L4
(spec files, check_loc2.py, check2.py, the L0 and L4 case splits), (3) sanity tests. Reviewer stance: assume a bug
until shown otherwise. Tools and logs for every test are in review/.
Status labels: OK = re-derived and correct; GAP-n = an unjustified or under-documented step, with severity
(HIGH: the conclusion may be false; MED: a correct step whose written argument is missing; LOW: documentation).

## Verdict (summary)
No HIGH gap found. The reduction is correct as re-derived below; every S8 local spec is a sound relaxation of its
lemma (labelled vertices provably distinct, all constraints true in a real minimal counterexample); both case splits
are exhaustive (checked from the spec contents, not the names); and on random genuine girth-5 graphs carrying each
configuration, the checker CNFs accept the real configuration (no over-constraining) while deliberately wrong
clauses are caught. Gaps are MED/LOW and are about write-up, not mathematics; see the list at the end.
Remaining trust base: the Python checkers check_loc2.py / check2.py (not formally verified, ~250 lines, re-read
line by line here and tested), drat-trim / lrat-check, and the paper proof of E2-RG+(8) (referee CORRECT).

## 1. The reduction, step by step

S8. G girth >= 5 with 2m > 7n contains an induced P10. Since the G5 target for average degree d in (7, 8] is an
induced path on >= d + 2 vertices and d + 2 <= 10, S8 is exactly G5 on (7, 8]; S7 (refereed) covers d <= 7. OK.

(R1) Minimal counterexample G (n minimal). Connected: some component C has 2m_C > 7n_C. OK.
(R2) delta >= 4: deleting v with deg v <= 3 gives 2(m - deg v) >= 2m - 6 > 7n - 7 = 7(n - 1); G - v is girth >= 5,
     and an induced path of G - v is induced in G. OK. (Not needed: "no adjacent degree-4 pair", used only by the
     redundant subcase a4x; the arithmetic e_inc = 7, 2m - 14 > 7(n - 2) is OK.)
(R3) Heavy root: max degree >= average > 7, so some h has deg h >= 8. OK.
(R4) L(h) <= 8: if h v2 .. v9 is an induced path (9 vertices), h has >= 7 neighbours w != v2. w ~ v2 is a triangle,
     w ~ v3 a C4 (h v2 v3 w), and each v_j (4 <= j <= 9) is adjacent to at most one neighbour of h (two give a C4
     through h). So at most 6 of the >= 7 are blocked, and w h v2 .. v9 is an induced P10 (h is not adjacent to v_j,
     j >= 3, since the path is induced). OK.
(R5) Layer count, assuming N4 = {} (L0). Every vertex is in B = {h} + N1 + N2 or in N3. An N3 vertex t has
     neighbours only in N2 and N3, so deg t = u + w and the edges are e(B) + sum_{N3} u + e(N3), i.e.
     2m = 2e(B) + sum_{N3} (2u + w) = 2e(B) + sum_{N3} (deg t + u t). OK.
(R6) 2e(B) <= 7(|B| - 1). G[B] is connected, girth >= 5, ecc(h) <= 2, and L_{G[B]}(h) <= L_G(h) <= 8 (an induced
     path of G[B] is induced in G). Non-root degrees in G[B] may be 1; deleting a non-root leaf keeps connectivity,
     ecc <= 2 (a leaf is interior to no shortest path), girth and L, lowers 2e by 2 and 7(|B| - 1) by 7. Iterating
     ends in a rooted graph with non-root degrees >= 2 (or h alone), where E2-RG+(8) (search/rgplus/
     e2_rgplus8_proof.md: connected, girth >= 5, ecc(r) <= 2, non-root degrees >= 2, L(r) <= 8 => 2m <= 7(n - 1);
     refereed CORRECT in search/rgplus/REVIEW.md section 3) applies. Hypotheses match exactly. OK.
     (The stronger -5|N1| slack quoted in s8_reduction.md is true but not used.)
(R7) If deg t + u t <= 7 for every t in N3 then 2m <= 7(|B| - 1) + 7|N3| = 7(n - 1) < 7n, contradiction. OK.
(R8) Case split of the violations deg + u >= 8, using deg >= 4 (R2) and u >= 1 (t in N3 has a neighbour in N2):
     u >= 4 (any degree: deg >= u >= 4 gives >= 8) = L1; u = 3, deg >= 5 = L2; u = 2, deg >= 6 = L3;
     u = 1, deg >= 7 = L4. u = 3, deg = 4 (sum 7), u = 2, deg <= 5, u = 1, deg <= 6 are allowed. Exhaustive. OK.
(R9) Dependency order: L0 is used by L2, L3, L4 (their specs put t's non-N2 neighbours in N3: UB 3 / LAYERS 3,
     which needs N4 = {}). L0's specs use none of L1..L4. No circularity. OK (GAP-3: not stated in s8_reduction.md).
Conclusion: L0 & L1 & L2 & L3 & L4 => S8. Correct.

## 2. What a local spec asserts, and why it is sound (applies to every spec)
Semantics (as re-encoded by check_loc2.py / check2.py, re-read line by line):
- every LABELLED name is an active vertex; EDGES are edges, NONEDGES non-edges, ONLY = exact neighbourhood;
- MINDEG v = d: v has >= d edges inside the model; v gets d - |fixed edges of v| ordered slot vertices (slot i
  active => slot i - 1 active; active slot is adjacent to its owner; inactive slot has no edges); SLOTDEPTH gives
  slots their own slots (min degree SLOTMIN = 4);
- distance variables D(v, k) = "dist_G(h, v) >= k" (k <= KMAX = 8), monotone, h at 0, everyone else >= 1, exact
  layers from LAYERS, ranges from LB / UB; an edge u w with D(u, k) forces D(w, k - 1); pairs whose distance ranges
  differ by >= 2 are non-edges;
- PARENTED (check2 only): v with chain length c gets chain vertices v^, v^^, ...; an active chain element with r
  steps left that is at exact distance k <= min(KMAX - 1, r + 1) has an active neighbour at exact distance k - 1;
- all triangles forbidden; C4 lines of the certificate forbid one 4-cycle each; a P line is an LH-vertex sequence
  starting at h or an LP-vertex sequence (LP, LH = 10, 9), and its clause says "not all consecutive edges, or a chord
  at index distance >= 4" (chords at distance 2 / 3 are excluded by the triangle clauses and by the consecutive C4
  clauses the checker adds next to it).
Soundness map (a minimal counterexample G with heavy root h and the lemma's configuration => a satisfying
assignment): send each labelled name to its vertex (they are distinct, per spec below); walk the owners in any
order and fill each owner's slots, in order, with its not-yet-chosen neighbours until it has d chosen neighbours
(possible: deg_G >= 4, and its fixed neighbours are chosen); for a chain, follow real parents (distance - 1) until
the current vertex already has a chosen neighbour one layer down; set every edge variable to adjacency in G
(the model graph is the induced subgraph H on the chosen vertices) and D to true distances in G. Every non-path
clause then holds in G (girth 5, delta >= 4, deg h >= 8, layer facts), and every path clause holds because an
induced path of H is induced in G (no P10, L(h) <= 8). So UNSAT of the CNF contradicts the configuration. OK.
Symmetry generators (SYMGEN, LEXSB, NIMG) are used only by the search tools, never by the checkers; a path clause
is valid for any vertex sequence, so images are harmless. The certified CNF contains no symmetry breaking. OK.
Search-side tools (pathprop, model2, locsat2) are not in the trust base: only the .pblk vertex lists pass to the
checker, which rebuilds every clause from them.

## 3. Per-lemma audit (labels distinct? constraints true?)
L1, spec_s8_u4x.py: t in N3, x1..x4 in N2 adjacent to t, parents p_i (distinct: p x_i t x_j would be a C4), two
  further neighbours s_i1, s_i2 of each p_i (deg p_i >= 4; in N2: a neighbour of p_i in N1 closes a triangle with h),
  q1..q4 = further neighbours of h (deg h >= 8). s_ij != x_k for k != i (s_ij = x_k gives the C4 p_i x_k t x_i),
  s_ij != s_kl for i != k (C4 h p_i s p_k), layers separate the rest. MINDEG 4 on x, s, q; depth-1 slots on x. OK.
  (a4x, degree-4 subcase with ONLY and MINDEG 5 on x, is redundant: u4x covers it.)
L2, spec_s8_u3x.py: x1..x3, p_i, s_ij as in L1; f1, f2 = two further neighbours of t (deg t >= 5), in N3 because
  u = 3 exactly and N4 = {} (the spec even allows N2: LB 2, UB 3, a relaxation). f != s_ij (an f in N2 equal to
  s_ij would give the C4 p_i s t x_i), f != x_i by choice. MINDEG t = 5 is met by its five fixed edges. OK.
L3, spec_s8_u2y.py: x1, x2 (u = 2), p1 != p2 (C4), f1..f4 = four further neighbours of t (deg >= 6), in N3; each
  f_j has an up-neighbour y_j in N2; y_j != x_i (triangle x_i t f_j), y_j != y_k (C4 y f_j t f_k); q1..q6. Parents
  of y_j and siblings of p_i are deliberately NOT labelled (they may coincide: README "Soundness fix 13:30"); p_i
  get depth-1 slots instead, which the greedy map may fill with already chosen vertices. OK.
L4, split/spec_u1s_*.py (base spec_s8_u1y.py): x1 (u = 1), p1, f1..f6 in N3 (deg >= 7), y_j as in L3. Each y_j has
  exactly one N1 neighbour (two would give a C4 through h). Case = partition of the y_j by N1 parent; the block with
  parent p1 (if any) gets edges p1 y_j (y_j p1 x1 t f_j is a 5-cycle, allowed); other blocks get distinct new N1
  vertices r_k (MINDEG 4); h keeps 8 labelled neighbours (p1 + r's + 7 - #r q's). Case 6_p6 is certified through
  6_p6_d, which only adds depth-1 slots on x1 and the f's (both true: every vertex has degree >= 4). OK.
L0, split/spec_n4t_* and spec_n4u_* (base spec_s8_n4b.py): y in N4, shortest path h p x z y; q1..q7; z (degree
  >= 4) has two further neighbours w1, w2 in N2..N4 (w != x, y by choice); y has three further neighbours v1..v3 in
  N3..N5. w_i != v_j (triangle z y w). Case = distances of the w's and v's. For v_i at distance 3 the refinement
  labels its N2 parent a_i: distinct (a v_i y v_j C4), != x (x z y v_i C4), != a distance-2 w (w z y v_i C4); the
  N1 parent of a_i is p or a new labelled b_k (distinct per block, h keeps 8 labelled neighbours). Parent chains:
  w at distance d gets a chain of length d - 1, v at distance <= 4 likewise (true parents). OK.

## 4. Exhaustiveness of the splits (review/audit_splits.py)
Parses the CONTENT of every leaf spec (edges, layers, min degrees, slot depths, chains), checks that the per-index
templates are uniform (so the renamings used below map a spec onto itself), and then enumerates every real
situation: L4: all 877 maps "y_j -> parent class" (set partitions of 6 labels with an optional p1 block);
L0: all 9 x 27 ordered distance vectors of (w1, w2, v1, v2, v3), and for the distance-3 v's every set partition of
their parents with an optional p block (391 situations). Each one is matched to a leaf with the same canonical
signature, and every matched leaf is solver-UNSAT and proof-checked. Result: L4 30 leaves, 0 uncovered; L0 96
leaves, 0 uncovered.

## 5. Sanity tests
(T1) Real-graph acceptance (review/embed_test.py, results review/embed_results.txt). For each certified instance
(L1 u4x, a4x; L2 u3x; L3 u2y; the 30 L4 leaves; the 96 L0 leaves) and 3 random seeds: build a genuine graph G of
girth >= 5, minimum degree >= 4, deg h >= 8, containing the labelled configuration at exactly the claimed layers
(random extra edges inside the core, degrees completed by bridges to copies of a random 4-regular girth-5 gadget),
apply the soundness map of section 2 literally, and solve the checker's CNF minus the path clauses under that
assignment. Expected SAT (the encoding accepts a real configuration); UNSAT would expose over-constraining.
Path clauses falsified by G are counted: they are genuine induced long paths of this random G, i.e. exactly the
reason the real lemma's UNSAT is not vacuous. RESULTS: see the table in section 7.
(T2) Teeth of T1: the same test with a deliberately wrong extra clause (edge h t forced; or one owner's degree
forced above its true degree) returns UNSAT, so T1 can detect over-constraining.
(T3) Boundary controls (review/controls/): pathprop on configurations the reduction ALLOWS (deg + u = 7) and on
weakened path conditions; SAT witnesses are re-validated by review/validate_sat.py (girth, degrees, no induced
P10, no induced 9-path from h; the validator itself rejects a planted 9-path from h). RESULTS: section 7.

## 6. Gaps found
- GAP-1 (LOW, doc): s8_reduction.md names superseded spec files (spec_s8_n4.py, u4.py, u3.py, u2.py, u1.py); the
  certified instances are spec_s8_u4x.py, spec_s8_u3x.py, spec_s8_u2y.py, split/spec_u1s_* (30) and
  split/L0_leaves.txt (96). Fixed in s8_reduction.md.
- GAP-2 (MED, write-up): the per-spec distinctness arguments and the soundness map for S8 were scattered over spec
  headers, README notes and s7_proof.md section 3. Written out in sections 2-3 above; s8_reduction.md now points here.
- GAP-3 (LOW): the L0 => (L2, L3, L4 specs) dependency was implicit. Stated in R9 and in s8_reduction.md.
- GAP-4 (LOW): e2_rgplus8_proof.md still says "needs an independent check" in its header although REVIEW.md
  records the referee verdict CORRECT. Not changed here (different folder); noted.
- GAP-5 (MED, residual risk): the checkers are unverified Python. They were re-read line by line and pass T1/T2,
  but T1 uses sparse random completions, so constraint interactions that need many coincidences among slot
  vertices are exercised only by the random core edges. A second independent checker (different author / language)
  or a Lean / verified-checker formalisation of the encoding would remove this.
- No HIGH gap. No fix to any certificate was needed, so no check was rerun.

## 7. Test results
(T1) real-graph acceptance: 130 certified instances x 3 random graphs = 390 runs, ALL SAT (real configuration
     accepted), 0 failures. Each run also reports how many certificate path clauses the random G falsifies (1 to
     90 per run): those are genuine induced P10s / 9-paths from h of that G, as they must be. Also SAT on the
     boundary control ctl_u3_deg4 below (3/3).
(T2) teeth: u4x with a forced wrong edge h t: UNSAT; u4x with one owner's degree forced above its real degree: UNSAT.
     So T1 does detect over-constraining.
(T3) audit_splits.py: L4 877 real parent patterns, L0 391 real situations, 0 uncovered, all covering leaves
     certified.
(T4) controls (pathprop, 1 h caps):
     - ctl_u3_deg4 (u = 3, deg t = 4: deg + u = 7, ALLOWED by the reduction): UNSAT (637k path clauses). Not a
       contradiction: the lemma statements are one-sided (a minimal counterexample is not expected to exist at
       all), and T1 shows this CNF accepts real configurations, so the UNSAT comes from valid path clauses only.
       It is a stronger true statement than L2 (pattern P7 in patterns.md: at k = 8, as at k = 7, an N3 vertex
       with three up-neighbours is already impossible). Not certified, not used.
     - u4x with only rooted paths (LP = 99), u4x with only global paths (LH = 99), u = 2 / deg 5 and u = 1 / deg 6
       boundary controls: see the lines appended below when they finish.
     - validate_sat.py accepts the old genuine SAT witness of 6_p6 (depth-0 model) and rejects a planted 9-path.
     - ctl_u4x_global (u4x with every rooted clause disabled, LH = 99, only induced P10s): UNSAT (535k path
       clauses). L1 does not need the L(h) <= 8 bound: rooted 9-paths are recovered from global P10s by single
       extension through a neighbour of h (R4), as expected. Not certified, not used.
     - Still running at 07:43 CET (1 h caps): ctl_u4x_rooted (rooted clauses only), ctl_u2_deg5, ctl_u1_deg6. None
       of them affects the verdict: they probe slack, not soundness. Any SAT witness will be checked with
       review/validate_sat.py before it is recorded here.
     - ctl_u4x_rooted (u4x with every global P10 clause disabled, LP = 99, only "no 9-path from h"): SAT after
       343k path clauses; the witness (review/controls/ctl_u4x_rooted.pblk.sat, 90 vertices) is VALID under
       review/validate_sat.py (girth >= 5, degrees, no 9-path from h). So L1 genuinely needs paths avoiding the
       rooted form: the rooted bound alone (an RG+(8)-type statement) does not exclude u = 4. Together with the
       global-only UNSAT above: the global P10 condition is the essential one. Same as at k = 7.
     - ctl_u2_deg5 and ctl_u1_deg6 (boundary controls, u = 2 / deg 5 and u = 1 / deg 6, both allowed by the count):
       UNRESOLVED at the 1 h cap (1.63M and 1.61M path clauses). No information either way; not needed.
