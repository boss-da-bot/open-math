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
