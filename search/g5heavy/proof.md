# G5 for every average degree: general framework, what is proved, what is not (2026-11-30, PAPER)

STATUS: NOT A PROOF OF G5 FOR ALL k. This file states the general (all-k) argument as far as it goes, proves
the parts that are proved, and marks every unproved step as GAP. Proved for all k: sections 1-3. Open: the three
program parts in sections 4-6. G5 is proved for average degree <= 7 (S7, refereed) and certified, but not yet
externally refereed, for average degree <= 8 (S8, s8_reduction.md + README.md + review.md).

## 0. Statement
S_k (k >= 3): every graph of girth >= 5 with 2m > (k - 1) n has an induced path on k + 2 vertices.
S_k for all k is G5 (an induced path on >= avgdeg + 2 vertices), hence WOWII 133 for triangle-free C4-free graphs.
Notation. P_j = induced path on j vertices. For a vertex h: N_i = vertices at distance i; L(h) = most vertices of
an induced path starting at h. For v in N_i (i >= 1): u(v) = |N(v) n N_{i-1}| (up-degree), w(v) = |N(v) n N_i|,
d(v) = |N(v) n N_{i+1}|; for v in N2, s(v) = |N(v) n N2|.

## 1. The minimal counterexample (proved, every k)
Let G be a counterexample to S_k with n minimal (MC).
(M1) G is connected. (Components: one of them is a smaller counterexample.)
(M2) delta >= ceil(k/2). If deg v <= (k - 1)/2 then 2(m - deg v) > (k - 1)(n - 1) and G - v is smaller.
(M3) Some h has deg h >= k (max degree >= average > k - 1). Fix such a heavy h.
(M4) L(h) <= k. Let Q = h v1 .. vk be induced (k + 1 vertices). A neighbour z != v1 of h is adjacent to no v_j
     with j = 2 (C4 h v1 v2 z) and to at most one of v3..vk (two give a C4 through h); and v_j has at most one
     neighbour in N(h) (C4). So at most k - 2 of the >= k - 1 other neighbours are blocked; a free z gives the
     induced path z h v1 .. vk on k + 2 vertices.
(M5) Girth facts: N1 is independent; a vertex of N2 has exactly one neighbour in N1 (its parent); two up-
     neighbours of any vertex have no common up-neighbour (C4), so the up-neighbours of t in N3 have distinct
     parents; a shortest path from h is induced.

## 2. The layer identity (proved, every k, any depth)
2m = sum over v != h of (2 u(v) + w(v)): an edge between layers is counted twice at its lower end, an edge inside a
layer once at each end. Hence

  (R_k)  sum_{v != h} (2u(v) + w(v)) <= (k - 1)(n - 1)  at a heavy h of the MC   ==>  S_k.

(R_k) is the rooted statement RG+(k) (search/rgplus/small_cases.md) specialised to the MC. With N4 = {} it splits as
2e(B) + sum_{t in N3} (deg t + u t), B = {h} u N1 u N2 (because 2u + w = deg + u when d = 0), and the S7/S8 proofs
bound the two terms separately: 2e(B) <= (k - 1)(|B| - 1) by E2-RG+(k) after leaf trimming, and deg + u <= k - 1
on N3 by the local lemmas.

## 3. Lemma B, the k-uniform blocking lemma (proved; brute-force checked)
Lemma B. G of girth >= 5 without induced P_{k+2}; h any vertex; P = h v1 .. v_{k-1} an induced path on k
vertices. Call z in N(h) - v1 free if N(z) n P = {h}. Then:
 (a) every child y of a free z (y in N(z) - h) has a neighbour on P, all its neighbours on P lie in N2 u N3, and
     distinct children of z have their P-neighbours at distinct vertices of P;
 (b) at most |P n N2| - 1 vertices of N(h) - v1 are not free;
 (c) sum_{z free} (deg z - 1) <= sum_{v in P n N2} s(v) + sum_{v in P n N3} u(v).
Proof. (a) y is in N2 (y ~ h is a triangle; y in N1 is impossible as N1 is independent). y is not on P: an N2
vertex of P adjacent to z has parent z, so z would not be free. y is not adjacent to v1 (y would have two N1
neighbours z and v1, a C4 through h). Vertices at distance >= 4 have no N2 neighbour. If y had no neighbour on
P - h, then y z h v1 .. v_{k-1} would be an induced path on k + 2 vertices (z free; y not adjacent to h or to
P - h). A vertex of P adjacent to two children y, y' of z gives the C4 v y z y'.
(b) If z in N(h) - v1 has a neighbour v_j (j >= 2): j = 2 gives the C4 h v1 v2 z; vertices of N_{>=3} have no N1
neighbour; N1 is independent. So v_j is in N2, v_j != v2 (whose parent is v1), and z is the unique parent of
v_j. Distinct non-free z use distinct such v_j.
(c) By (a), each child of a free z is charged to a distinct vertex v of P n (N2 u N3), and the edge yv is an N2
neighbour of v, counted in s(v) (v in N2) or u(v) (v in N3); different z give different children. QED.
Corollary B'. If deg h >= k and delta >= delta0, then for every induced path P from h on k vertices
   (delta0 - 1)(k - |P n N2|) <= sum_{P n N2} s + sum_{P n N3} u.
(At least deg h - 1 - (|P n N2| - 1) >= k - |P n N2| neighbours are free, each with deg z - 1 >= delta0 - 1.)
Check: general/check_lemmaB.py tests (a), (b), (c) by brute force on random girth >= 5 graphs with n = 10..18,
k = (longest induced path) - 1, every root and every induced k-vertex path from it: 22,670 paths, 0 failures
(general/lb_*.log). Lemma B is the all-k form of the constraint that dominates the S7 and S8 certificates
(patterns.md 8.1: rooted paths plus double extensions through h are 56-98% of every UNSAT core).

## 4. Part 1: E2-RG+(k) for all k  -- GAP for k >= 9
E2-RG+(l): (R, r) rooted, girth >= 5, ecc(r) <= 2, L(r) <= l  ==>  2m <= (l - 1)(n - 1) (strong form E2S(l):
sum_{N2} s <= (l - 3)|N2|).
- Proved: l <= 8 (e2_rgplus7_proof.md, e2_rgplus8_proof.md, refereed CORRECT in search/rgplus/REVIEW.md).
- For every l >= 7: Lemma C_l (e2_rgplus9_partial.md, paper) bounds an N2 vertex w with s(w) >= l - 2 by
  following chains of length t = l - 5 and blocking counts (the same mechanism as Lemma B).
- l = 9: large s closed on paper; s = 7, 8 OPEN. General l: the range l - 3 < s < l - 2 + (chain slack) and the
  discharging between low-s receivers and high-s donors are OPEN. No uniform argument exists yet.
GAP 1: E2-RG+(l) for l >= 9.

## 5. Part 2: the local lemmas for all k  -- GAP
Needed, at a heavy h of the S_k MC: (L0_k) a depth bound and (L_k) deg + u <= k - 1 on the last layer, or
directly (R_k).
- Proved: k = 7 (stronger: N3 = {}, s7_proof.md, refereed); k = 8 (N4 = {} and L1-L4, certified by SAT with
  checked DRAT/LRAT proofs, review.md).
- Depth is not k-uniform in the data: the proved depth bound is ecc(h) <= 2 at k = 7 and <= 3 at k = 8. Nothing
  supports N4 = {} for large k, so a general proof should work with (R_k) at arbitrary depth, not with a fixed
  ball. (This corrects the program in patterns.md 8.3, which assumed N4 = {} for all k.)
- What Lemma B gives. If the local bound held, then u <= k - 1 - deg <= floor(k/2) - 1 on the last layer (by M2),
  and Corollary B' with delta0 = ceil(k/2) forces every k-vertex rooted path P to satisfy
     sum_{P n N2} s >= (ceil(k/2) - 1)(k - |P n N2|) - (floor(k/2) - 1)|P n N3| > 0.
  So long rooted paths must pass through N2 vertices of large s: Parts 1 and 2 are coupled through s, and a proof
  must discharge the N3 excess (deg + u - (k - 1))^+ against the E2 slack sum (l - 3 - s) on N2 at the same time.
- THE MAIN RISK, NOT RESOLVED. Lemma B needs an induced rooted path on exactly k vertices through the
  configuration, while (M4) forbids k + 1. A vertex t in N3 starts at position 4 (h p x t), so B applies only
  if the path continues k - 4 more steps beyond t; whether it does is exactly what L(h) <= k restricts. In every
  k = 7, 8 core both kinds of clause occur (R = no (k+1)-path, Gh = double extensions of k-paths), i.e. the
  certificates use both sides at once, but no counting argument that does so uniformly has been found.
- Re-rooting (evidence only). Where several N2 children y_j share one N1 parent r, the non-h paths in the cores run
  through r between two of its children: u1s_33_p3: 763 of 766 non-h core paths use p1 or r1; u1s_6_n: 21,787 of
  23,681 use r1, 21,580 with r1 between two y's (patterns_data/). The induction "a shared parent with >= k children
  is heavy, apply B at it" is the natural next step, but the shared parent has degree >= (children used) + 1,
  which reaches k only in the concentrated cases; the intermediate cases (u1s_2211, 33) have no heavy hub.
GAP 2: (L0_k) and (L_k), or (R_k), for k >= 9.

## 6. Part 3: the discharging potential  -- GAP
Candidate: Phi = sum_{last layer} (deg + u - (k - 1))^+ - sum_{N2} (l - 3 - s) - 5|N1|-type slack; the claim
would be that every unit of Phi is charged, via Corollary B', to an unused up-edge budget. Not constructed; no
charging rule has been verified even at k = 8 (the k = 8 proof is by SAT, not by charging).
GAP 3.

## 7. Evidence at k = 9 (SAT, evidence only)
k9/spec_s9_u4.py (S9 analogue of L1: u >= 4, delta >= 5, LP = 11, LH = 10): see k9/s9_u4.log; still running at
the time of writing (UNRESOLVED after ~2.3 * 10^5 path clauses). Not a proof step either way.

## 8. Exactly where the general proof fails
1. GAP 1 (E2-RG+(l), l >= 9): the middle range of s at l = 9 (s = 7, 8) is open on paper; no l-uniform discharging.
2. GAP 2 (local lemmas): no k-uniform argument; the depth bound itself is k-dependent in the data; Lemma B needs
   rooted k-paths whose existence is the thing being controlled (main risk unresolved).
3. GAP 3: no discharging rule exists.
What IS proved for all k: sections 1-3 (MC facts, the layer identity reducing S_k to (R_k), Lemma B and B').
None of these is new enough to give G5 alone: (R_k) is RG+(k) restricted to the MC, an open conjecture for k >= 7.

## 9. Reproduction
python3 general/check_lemmaB.py SEED ITERS     (Lemma B brute-force test)
python3 patterns_data/core_paths.py SPEC BLK CHECKER DUMP   (core statistics, patterns.md 8.1)
