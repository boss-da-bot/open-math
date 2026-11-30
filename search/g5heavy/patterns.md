# Patterns from S7 and S8 (draft, 2026-11-29; to be finalised when S8 closes)

Status labels: SAT-verified = pathprop UNSAT, CNF rebuilt by an independent checker, DRUP/DRAT proof checked by
drat-trim. Everything about "why" below is our reading of which features the models needed, not a proof.

## 1. The common skeleton (S7 and S8 identical up to the constant)
Sk (G5 for average degree <= k, target induced P_{k+2}):
1. Minimal counterexample: delta >= k/2 + 1/2 rounded up (4 for k = 7, 8); low-degree adjacent pairs deletable.
2. Heavy root h with deg h >= k (exists since avg > k - 1), and the single-extension bound L(h) <= k
   (no induced path on k + 1 vertices starting at h): one extra neighbour of h always extends a long h-path.
3. Layers N_i from h. B = {h} + N1 + N2 is a rooted ecc-2 graph, bounded by E2-RG+(k) (paper, refereed for 7, 8).
4. The excess must come from N3: 2m = 2e(B) + sum_{N3}(deg t + u t). So it suffices that every t in N3 has
   deg t + u t <= k (u = number of N2 neighbours), plus N4 empty.
5. Each forbidden local pattern is a finite configuration around h, killed by SAT.

## 2. The reducible configurations (what got killed)
| degree | lemma | configuration (t in N3) | how it closed |
|---|---|---|---|
| 7 | main | u >= 3 | 1 model, UNSAT (refereed) |
| 7 | N4, u = 2, u = 1 | deg + u >= 8 | 1 model each, UNSAT |
| 8 | L1 | u >= 4 | depth-1 slots on the x's (u4x), VERIFIED |
| 8 | L2 | u = 3, deg >= 5 | depth-1 slots on the x's (u3x), drat-trim pending |
| 8 | L3 | u = 2, deg >= 6 | depth-1 slots on p's and y's (u2y), drat-trim pending |
| 8 | L4 | u = 1, deg >= 7 | 30-case split on the parents of the y_j, 30/30 UNSAT |
| 8 | L0 | N4 nonempty | 60-case split on distances of z's and y's further neighbours; 53 direct UNSAT, the 7 cases with two or three of y's neighbours at distance 3 closed by labelling those neighbours' N2 parents and splitting on their N1 parents (43 subcases) |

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
  deg t + u t <= k, and N4 = {}. Verified for k = 7, and for k = 8 except L0 (pending) and pending certificates.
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
