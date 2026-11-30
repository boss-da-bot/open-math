# Patterns from S7 and S8 (2026-11-30, final for k = 8: all local lemmas proof-checked)

Status labels: SAT-verified = pathprop UNSAT, CNF rebuilt by an independent checker, DRUP/DRAT proof checked by
drat-trim. Everything about "why" below is our reading of which features the models needed, not a proof.

## 1. The common skeleton (S7 and S8 identical up to the constant)
Sk (G5 for average degree <= k, target induced P_{k+2}):
1. Minimal counterexample: delta >= k/2 + 1/2 rounded up (4 for k = 7, 8); low-degree adjacent pairs deletable.
2. Heavy root h with deg h >= k (exists since avg > k - 1), and the single-extension bound L(h) <= k
   (no induced path on k + 1 vertices starting at h): one extra neighbour of h always extends a long h-path.
3. Layers N_i from h. B = {h} + N1 + N2 is a rooted ecc-2 graph, bounded by E2-RG+(k) (paper, refereed for 7, 8).
4. The excess must come from N3: 2m = 2e(B) + sum_{N3}(deg t + u t), and E2-RG+(k) gives 2e(B) <= (k - 1)(|B| - 1) - c|N1| (c = 5 for k = 8). So it
   suffices that every t in N3 has deg t + u t <= k - 1 (u = number of N2 neighbours), plus N4 empty.
   Equivalently the forbidden configurations are exactly "t in N3 with deg t + u t >= k" (with deg t >= 4).
5. Each forbidden local pattern is a finite configuration around h, killed by SAT.

## 2. The reducible configurations (what got killed)
| degree | lemma | configuration (t in N3) | how it closed |
|---|---|---|---|
| 7 | main | u >= 3 | 1 model, UNSAT (refereed) |
| 7 | N4; u = 2, deg >= 5; u = 1, deg >= 6 | deg + u >= 7 | 1 model each, UNSAT, drat-trim VERIFIED |
| 8 | L1 | u >= 4 | depth-1 slots on the x's (u4x), drat-trim VERIFIED |
| 8 | L2 | u = 3, deg >= 5 | depth-1 slots on the x's (u3x), 14.6M-clause CNF; drat-trim VERIFIED (4.7 h) |
| 8 | L3 | u = 2, deg >= 6 | depth-1 slots on p's and y's (u2y), 12.7M-clause CNF; CaDiCaL LRAT (7.6 GB) lrat-check VERIFIED in 111 s |
| 8 | L4 | u = 1, deg >= 7 | 30-case split on the parents of the y_j; 30/30 UNSAT and drat-trim VERIFIED; the hard case 6_p6 (all y_j on p1) needed depth-1 slots, 23 min solve, 2.5 h drat-trim |
| 8 | L0 | N4 nonempty | 60-case split on distances of z's and y's further neighbours; 53 direct UNSAT, the 7 cases with two or three of y's neighbours at distance 3 closed by labelling those neighbours' N2 parents and splitting on their N1 parents (43 subcases); 96 leaves, all drat-trim VERIFIED; largest 3.7M clauses / 11 min solve / 48 min drat-trim; most leaves under 1 min |

Proof-check status per lemma is the table at the top of README.md (status.py); that table, not this file, is authoritative.

## 3. What repeated (propagation features that mattered)
- (P1) Two kinds of long paths are needed together: global induced P_{k+2} and rooted induced paths from h on
  k + 1 vertices. Dropping the global condition makes the S7 model SAT (control in s7_proof.md), and the L4 / L0
  models only closed once h-rooted paths were visible (parents of N2 vertices labelled).
- (P2) "Depth-1 neighbourhoods": every SAT witness of a too-small model was a tree whose outer vertices had degree
  1 or 2. Giving each up-neighbour its own neighbours of degree >= 4 (one more layer) was exactly what turned
  L1, L2, L3, B5 and the hard L4 case 6_p6 UNSAT. Locally: the radius needed grows by about one per degree step.
- (P3) "Fan" configurations: t with many neighbours f_j, each f_j with an up-neighbour y_j. Paths of the form
  x - t - f_i - y_i - r_i - h - r_j - y_j - f_j (through h) and y_i - f_i - t - f_j - y_j - ... are the
  certificates. The case split on whether y_i, y_j share an N1 parent (and whether that parent is p1) is the
  decisive split; when all y_j hang on p1 (case 6_p6), p1 becomes a second heavy vertex and one more layer is
  needed.
- (P4) Girth-5 distinctness does most of the bookkeeping: all labelled vertices of the configurations are forced
  distinct by "no C3, no C4", which is why fixed labelled skeletons + anonymous degree slots are sound.

- (P5) The same split closed both hard lemmas. In L4 (fan of f_j with up-neighbours y_j) and in L0 (y with
  neighbours v_i at distance 3) the decisive step was identical: label the route back to h (N2 parent, then N1
  parent), observe that girth 5 forces these parents to be distinct up to one level, and split on which of them
  share an N1 parent, and whether that parent is the configuration's own N1 vertex (p1 / p). Every subcase then
  closed in seconds to minutes. Without the labelled routes, 4-hour runs did not finish.
- (P6) Hard cases are the "pulled-back" ones: the most expensive configurations always had as many vertices as
  possible as close to h as allowed (all v_i at distance 3, all y_j on p1). Configurations that point outward
  (neighbours at distance 4 or 5) die immediately, because they create long induced paths away from h.

## 4. Candidate general statements (conjectural, unproved)
- (C1) Local lemma family: in a minimal counterexample to Sk with heavy root h, every t in N3 has
  deg t + u t <= k - 1, and N4 = {}. SAT-verified for k = 7 and k = 8 (all certificates checked; the reductions are PAPER).
- (C2) Route lemma (suggested by P5, P6): in a minimal counterexample with heavy root h, if a vertex t at distance
  >= 2 has r neighbours whose shortest routes to h are pairwise internally disjoint, then t lies on an induced
  path of about 2 * dist(t, h) + r vertices through h. Taking r and dist large enough relative to k gives the
  local lemmas uniformly. This is the shape of a general argument but is unproved: the SAT runs only show it at
  k = 7, 8, and the shared-parent cases (P3, 6_p6) are exactly where disjointness fails and a second heavy vertex
  appears.
- (C2') Discharging version: give each N3 vertex charge deg + u - k and move charge along its routes to N1; the
  E2-RG+(k) slack (5|N1| + 6) is what must absorb it. The splits suggest each N1 vertex receives charge from at
  most a bounded number of routes before it becomes heavy itself (then recurse at the new heavy vertex).
- (C3) A uniform version of P2: "an N3 vertex with deg + u > k forces an induced P_{k+2} within distance
  ceil(k/2) - 1 of t". If true with a uniform proof, it would replace the SAT lemmas.

## 5. Cost growth, and what it says about k = 9, 10
- S7: four single models, each solved in seconds to minutes. S8: two single models of 13 to 15M clauses (hours of
  CaDiCaL, multi-GB proofs) plus 126 split leaves. The number of labelled vertices needed grew by about one layer
  (P2) and the case splits appeared exactly where shared parents occur (P3, P5).
- Extrapolating: k = 9 adds the configurations deg + u >= 9 with delta still 4 or 5 (delta >= ceil((k+1)/2) = 5 for
  k = 9, which removes all degree-4 cases and may make S9 easier in places, not only harder). A degree-by-degree
  route therefore probably reaches 9 and maybe 10, but every k needs its own E2-RG+(k) bound and its own local
  lemmas, so it can never give all n.

## 6. The most promising route to a general proof
1. The local lemmas never used the E2 slack 5|N1| + 6 (s8_reduction.md). A discharging rule that sends the charge
   deg t + u t - (k - 1) of each N3 vertex along its route to N1 (C2') only needs the weaker statement
   sum_{N3}(deg + u - k + 1) <= 5|N1| + 6, which is uniform in k in shape.
2. What must be proved uniformly is the route lemma C2: disjoint routes to h from the neighbourhood of a far vertex
   give an induced path of length about 2 dist + r through h, and the only obstruction is a shared N1 parent, which
   makes that parent heavy (degree >= k) so that one can re-root there. All hard SAT cases at k = 8 were exactly
   these shared-parent configurations (6_p6, the 333 cases of L0).
3. Concrete next experiment: state C2 as a finite lemma for small (dist, r) and SAT-check it independently of k;
   if it holds with the same constants at k = 7, 8, 9, that is evidence for a uniform proof, and it isolates the
   re-rooting step as the one piece that needs a human argument (an induction on the number of heavy vertices).

## 7. Practical lessons for the next k
- Certify with LRAT, not DRAT: the L3 LRAT proof (7.6 GB) checked in 2 minutes with lrat-check, while drat-trim on
  comparable DRAT proofs took 2.5 to 4.7 hours and needed up to 7 GB of memory.
- Split early on route structure (P5) instead of waiting for monolithic runs: every split leaf at k = 8 solved in
  under 11 minutes, while the unsplit L0 and L4 models timed out at 4 hours.

## 8. Toward all k (review round, 2026-11-30)

### 8.1 What the certificates actually use (patterns_data/core_paths.py)
For each instance: rebuild the checker CNF, put a selector on every path clause, extract and shrink an UNSAT core,
classify the core paths. R = induced (k+1)-vertex path from h (the bound L(h) <= k); Gh(a, b) = induced P_{k+2}
through h with arms of a and b vertices; G = induced P_{k+2} avoiding h.

Share of the shrunk core made of R + Gh(2, k - 1) paths (percentages from the review-round runs; the full
count line is kept only for u1s_33_p3 in patterns_data/core_dump.log, the others were printed to the terminal):

| instance | k | R + Gh(2, k-1) share | G (avoids h) share |
|---|---|---|---|
| S7 main (spec_s7_n3) | 7 | 56% | 36% |
| S7 u = 2 | 7 | 89% | small |
| S7 u = 1 | 7 | 86% | small |
| L0 leaf n4u_22_333_111n | 8 | 81% | small |
| L0 leaf n4u_34_333_21p1 | 8 | 81% | small |
| L0 leaf n4t_22_455 | 8 | 98% | small |
| L0 leaf n4t_44_555 | 8 | 92% | small |
| L4 leaf u1s_111111_n (six distinct parents) | 8 | 90% | small |
| L4 leaf u1s_2211_p1 | 8 | 85% | small |
| L4 leaf u1s_6_n (one shared parent) | 8 | 64% | 32% |
| L4 leaf u1s_33_p3 (two shared parents) | 8 | 58% (939 R + 241 Gh(2,7) of 2042) | 38% (766) |

(P8) Rooted paths and their "double extension" through h (an N1 vertex z and one of its children y prepended to
a k-vertex rooted path: arms (2, k - 1)) make up 56-98% of every core, at both k = 7 and k = 8. Paths avoiding h
are a minority except where several y_j share an N1 parent.
(P9) Re-rooting is visible in the data: in u1s_33_p3 (y1..y3 on p1, y4..y6 on r1), 763 of the 766 core paths that
avoid h pass through p1 or r1; 586 contain a segment y_i - r1 - y_j and 550 a segment y_i - p1 - y_j (the
hub between two of its own children). The shared parent plays exactly the role of h: a vertex with many children whose
rooted paths and double extensions do the work.
(P7) Boundary control (review.md T4): an N3 vertex with u = 3 and degree 4 (deg + u = 7, which the counting
allows) is ALSO impossible in the k = 8 local model, as u >= 3 was at k = 7. So the S8 lemmas have slack, and the
E2 slack (5|N1|) is unused too: the method is not at its limit at k = 8.
(P10) Global-only control: L1 (u4x) stays UNSAT with every rooted clause removed (only induced P10s), consistent
with R being derivable from global paths by single extension (R4) when h's neighbours are present.

### 8.2 The blocking lemma (paper, new, needs a re-read)
Lemma B. Let G have girth >= 5 and no induced P_{k+2}, h a vertex, N_i the layers from h, and P = h v1 .. v_{k-1}
an induced path from h on k vertices. Call z in N(h) - v1 free if z has no neighbour on P other than h. Then for
every free z, the children of z (its neighbours other than h) are pairwise adjacent to DISTINCT vertices of
P n (N2 u N3), and every child is adjacent to one of them. Consequently
  (i)  deg z - 1 <= |P n (N2 u N3)| for every free z, and
  (ii) sum over free z of (deg z - 1) <= sum_{v in P n N2} s(v) + sum_{v in P n N3} u(v),
where s(v) = number of N2 neighbours of v and u(v) = number of N2 neighbours of an N3 vertex v.
Moreover at most |P n N2| - 1 neighbours of h other than v1 are not free: if z in N(h) - v1 is adjacent to
some v_j (j >= 2), then j = 2 gives the C4 h v1 v2 z, vertices of N3 or deeper have no N1 neighbour, and N1 is
independent (triangle-free); so v_j is in N2 - v2 and z is its unique N1 neighbour (two would give a C4 via h).
Proof. y a child of z: y is in N2 (y ~ h is a triangle, y in N1 is a triangle). y != v_j (else z is v_j's parent,
not free). y not ~ v1 (v1 and z would be two N1 neighbours of y: C4 through h). If y has no neighbour on P - h,
then y z h v1 .. v_{k-1} is an induced path on k + 2 vertices (z is free, y is not adjacent to h or to P - h):
contradiction. A vertex v_j adjacent to two children y, y' of z gives the C4 v_j y z y'. N2 neighbours of v_j that
are children of z are counted in s(v_j) or u(v_j). QED.
Corollary B'. With deg h >= k and minimum degree delta: if h starts an induced path P on k vertices, then
  (delta - 1)(k - |P n N2|) <= sum_{P n N2} s + sum_{P n N3} u.
Reading: every long rooted path must run through a region whose N2 / N3 vertices have many up-edges. This is the
k-uniform core of the Gh(2, k - 1) clauses in P8, and the same "end rule" drives the E2 proofs (F1 / F2 and
Lemma C_l in search/rgplus/e2_rgplus8_proof.md and e2_rgplus9_partial.md). So the whole program, the E2 bound and
the local lemmas alike, runs on one mechanism: rooted paths plus blocking counts.

### 8.3 Proposed general argument (program, not a proof)
Target: for every k >= 7, the S_k minimal counterexample (delta >= ceil(k/2), heavy h with L(h) <= k) has
N4 = {} and deg + u <= k - 1 on N3 (then E2-RG+(k) finishes, as in R5-R7 of review.md).
1. E2-RG+(k) for all k. Lemma C_l is already stated for every l >= 7 (e2_rgplus9_partial.md); what is open is the
   small-s range (s = 7, 8 at l = 9). Needed: a uniform discharging for the low-s vertices.
2. Local lemmas via Lemma B + re-rooting. For t in N3 with u up-neighbours x_i (distinct parents p_i) and further
   neighbours f_j: build rooted paths h p_i x_i t f_j ... (and h p_j' y_j f_j t ...) and apply Corollary B' to each;
   each application charges the blocking to up-edges of N2 / N3 vertices on the path. A configuration survives
   only if those up-edges are concentrated on a few N1 vertices (shared parents), and then such an N1 vertex r has
   degree >= (number of children used) + 1; once that reaches k it is itself heavy, L(r) <= k, and the same lemma
   applies at r (P9). The induction parameter would be the number of heavy vertices within distance 3 of t.
3. Potential function for the induction: Phi = sum over N3 vertices of (deg + u - (k - 1))^+ minus the E2 slack
   sum_{N1} (deg - 1)... ; the claim to prove is that every unit of Phi is charged by Corollary B' to an up-edge at
   a vertex whose own budget is still unused (discharging along the routes to N1, C2' above).
Evidence: P8 (rooted + double extension carry most of every certificate, at both k), P9 (the remaining global
paths are rooted at a shared parent), P7 / E2 slack (the k = 8 instance is not tight), and the k = 9 run in 8.4.
Main risk: Corollary B' needs a rooted path on exactly k vertices; whether long rooted paths exist through a
given t is itself what L(h) <= k limits, so step 2 needs a two-sided argument (long enough to apply B', short enough
for L(h) <= k). Both appear in every core (R and Gh), which is encouraging but not a proof.

## 9. S7 / S8 / S9 side by side (2026-11-30; k = 9 column is evidence, see s9_reduction.md)

| | k = 7 | k = 8 | k = 9 |
|---|---|---|---|
| target | induced P9 | induced P10 | induced P11 |
| delta of MC | 4 | 4 | 5 |
| adjacent min-degree pair deletable | no (e_inc 7 > 6) | yes (7 <= 7) | no (9 > 8) |
| heavy root | deg >= 7, L(h) <= 7 | deg >= 8, L(h) <= 8 | deg >= 9, L(h) <= 9 |
| proved depth at h | ecc <= 2 (N3 empty) | ecc <= 3 (N4 empty, 96 leaves) | unknown; N4 empty not attempted (infeasible here) |
| ball bound | E2-RG+(7), slack 4 per N1 | E2-RG+(8), slack 5 per N1 (unused) | E2-RG+(9) OPEN (s = 7, 8) |
| last-layer bound needed | (none: layer empty) | deg + u <= 7 | deg + u <= 8 |
| max u actually possible on last layer | (layer empty) | <= 2 (u = 3 impossible even at deg 4, control) | see L1_9 / u3d5 runs below |
| path clauses, u >= 4 lemma | - | 468k (u4x) | see below |
| core: R + Gh(2, k-1) share | 56-89% | 58-98% | see below |
| core: paths avoiding h | 36% (main), small (u-lemmas) | small, except shared-parent cases 32-38%, 92-99% of them through the shared parent | see below |

Observations so far:
(Q1) The depth grows by one from k = 7 to k = 8. With two data points the guess "ecc(h) <= k - 5 at a heavy
root of the MC" is consistent but unsupported; it would make the last layer N_{k-4}.
(Q2) The up-degree on the last layer is far below the counting threshold: the counting allows u = 3 at k = 8
(deg 4) but it is impossible. Conjecture U: at a heavy root of the S_k MC every last-layer vertex has u <= 2,
for every k >= 8. If U holds, deg + u <= k - 1 reduces to deg <= k - 3 for u = 2 and deg <= k - 2 for u = 1.
(Q3) The same two clause families (rooted paths and double extensions through h, i.e. Lemma B) carry most of every
certificate; the rest goes through a high-degree shared parent (re-rooting). Nothing new appears from k = 7 to 8.
(Q4) Rooted vs global (S8 review controls): u4x with only global P10 clauses is UNSAT; with only rooted 9-path
clauses it is SAT (validated 90-vertex witness). So the k = 8 local lemmas are statements about the global
P_{k+2} condition, not RG+(8)-type rooted statements; Lemma B (a global double extension) is the right kind of tool.
(Q5) k = 9 status at 08:08 CET: L1_9 (u >= 4) unresolved after 500k path clauses / 34 min CPU (S8 u4x closed at
468k); L2_9, L3_9 and the u3d5 control (Conjecture U at k = 9) are in their first hour. Encodings pass the same
adversarial controls as S8 (real-graph acceptance 9/9 SAT, planted errors 6/6 UNSAT, review/embed_k9.txt).
Caps: L1_9 2 h (until ~09:33), the others 4 h (until ~12:00). Results get appended here.

### Conjectured general rule (from k = 7, 8; k = 9 pending)
At a heavy root h of the S_k minimal counterexample:
 (G1) depth: ecc(h) <= k - 5;
 (G2) up-degree: every vertex of the last layer has u <= 2 (Conjecture U);
 (G3) budget: deg + u <= k - 1 on the last layer, and E2-type bounds on the inner layers;
 (G4) mechanism: every obstruction is a rooted path, a double extension through h (Lemma B), or the same at a
      shared parent that has become a hub (re-rooting).
Status: G1-G3 hold at k = 7, 8 (proved / certified); G4 is what every core shows. None is proved for general k.
