# Theorem S7: G5 for average degree <= 7 (2026-11-29, paper + verified SAT certificate)

Theorem. Every graph of girth >= 5 with average degree d in (6, 7] has an induced path on 9 vertices (>= d + 2).
Together with RG+(<= 6) (rgplus6_proof.md, referee CORRECT), G5 holds for all average degrees <= 7.

Status: PAPER, needs an independent re-read of sections 2 and 4 (new). Not in Lean.
Uses: (a) Theorem N4 and Theorem "every N3 vertex has degree 4" of k4_n4.md, under (H4); referee CORRECT
(rgplus/REVIEW.md section 6). N4 was also re-proved by SAT in this setting (spec_s7_n4.py, drat-trim VERIFIED).
(b) E2-RG+(7) (e2_rgplus7_proof.md; referee CORRECT): connected rooted (R, r), girth >= 5, ecc(r) <= 2, non-root
degrees >= 2, L(r) <= 7 => 2m <= 6(n - 1). (c) The UNSAT certificate of section 4 (drat-trim VERIFIED).

## 1. Minimal counterexample
Let G have girth >= 5, 2m > 6n, no induced P9, and n minimal.
(M0) G is connected: some component has 2m_C > 6n_C and is a smaller counterexample otherwise.
(M1) delta >= 4: deleting v with deg <= 3 gives 2m - 2deg > 6(n - 1); induced paths of G - v are induced in G.
(M3) Every h with deg(h) >= 7 has L(h) <= 7 (L = max vertices of an induced path starting at h). Given an induced
path h v2 ... v8: h has >= 6 neighbours w != v2; w is off the path (v3..v8 are not adjacent to h); w ~ v2 is a
triangle, w ~ v3 is a C4 (h v2 v3 w), and each v_j (j >= 4) sees at most one neighbour of h (C4). So at most 5 of
the >= 6 are blocked, and w h v2 ... v8 is an induced P9. Contradiction.
A vertex h of degree >= 7 exists (d > 6). Fix it. Layers N_i = vertices at distance i from h.

## 2. Structure at h
(G, h) satisfies (H4): girth >= 5, connected, non-root degrees >= 4, L(h) <= 7. By (a): N4 is empty and every
N3 vertex has degree exactly 4. For t in N3 let u(t) = |N(t) & N2|, w(t) = |N(t) & N3| (u + w = 4, u >= 1).
Let B = {h} + N1 + N2. Then 2m = 2e(B) + sum_{t in N3} (2u(t) + w(t)) = 2e(B) + sum_{N3} (4 + u(t)).
G[B] is connected with ecc(h) <= 2, girth >= 5, and L_{G[B]}(h) <= 7 (induced paths of G[B] are induced in G).
Repeatedly deleting a non-root vertex of degree 1 in G[B] keeps all hypotheses, lowers 2m by 2 and 6(n - 1) by 6;
the end result has non-root degrees >= 2 (or is the root alone), so by (b) 2e(B) <= 6(|B| - 1).
If every t in N3 has u(t) <= 2, then 2m <= 6(|B| - 1) + 6|N3| = 6(n - 1) < 6n. Contradiction.
So some t in N3 has u(t) >= 3: neighbours x1, x2, x3 in N2 and a 4th neighbour f (in N2 or N3), and no others.

## 3. The local configuration (soundness of the relaxation)
Let p_i be a neighbour of x_i in N1. The p_i are distinct (p x_i t x_j p is a C4). deg(p_i) >= 4, so p_i has two
neighbours s_i1, s_i2 other than h and x_i; they are not adjacent to h (triangle), so lie in N2.
All 15 vertices h, p1..3, x1..3, t, f, s_ij are distinct: s_ij != x_k (k != i: C4 p_i x_i t x_k), s_ij != f
(C4 p_i x_i t f), s_ij = s_kl with i != k gives C4 h p_i s p_k, f is not h or any p_i (f has distance >= 2).
Choose further vertices: for each v in the list x1, x2, x3, s11, ..., s32, f, in this order, add neighbours of v
not yet chosen until v has 4 chosen neighbours. x_i already has p_i, t; s_ij has p_i; f has t; so at most 2, 3, 3
new vertices are added for each; record them as the slots of v (in order).
Let H be the induced subgraph of G on the chosen vertices. H satisfies: the fixed edges; girth >= 5; deg_H >= 4
for x_i, s_ij, f and t; t is adjacent exactly to x1, x2, x3, f (deg_G(t) = 4); h not adjacent to x_i, f, t; every
used slot is adjacent to its owner, unused slots are absent, slots are used in order. H has no induced P9 and no
induced 8-vertex path starting at h, since induced paths of H are induced in G and L(h) <= 7.
This is exactly an assignment satisfying the CNF of n3sat2.py 2 3 3 2 (and of check_n3.py).

## 4. The certificate
n3sat2.py 2 3 3 2 400000 0 3 40: UNSAT after 1144 CEGAR rounds; every added clause forbids one specific induced
P9 or one induced 8-path from h, hence is satisfied by H. check_n3.py rebuilds the CNF independently (own
numbering, totalizer encoding), re-validates all 87,859 path clauses, Glucose4 returns UNSAT with a DRUP proof,
drat-trim: s VERIFIED. Certificate: cert_main.json.gz. Hence H cannot exist: contradiction with section 2.
Robustness: also UNSAT with 3 siblings per p_i, with 10 paths per round, under locsat.py (lazy girth), and with
symmetry images. Control: dropping the global "no P9" (keeping only L(h) <= 7) makes it SAT, so the global
condition is essential; this is why the rooted RG+(7) analysis could not close the same case.  QED.

## 5. What this does and does not give
- It does not prove RG+(7) (the rooted statement); it proves the global G5 statement directly.
- Corollary: radius-2 triangle-free C4-free graphs with 6 < d <= 7 satisfy 133 regardless of centre degrees
  (they have girth >= 5 and d + 2 >= rad + l since l = d and rad = 2).
