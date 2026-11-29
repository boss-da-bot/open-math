# RG+(7): state of the proof (consolidated 05:25 CET, 2026-11-29)

RG+(7): a connected rooted graph (R, r) of girth >= 5, non-root degrees >= 2, with no induced path from r on more than
7 vertices, has 2m <= 6(n - 1). Proven cases: ecc(r) <= 2 (e2_rgplus7_proof.md). Everything below is paper only,
not in Lean, written overnight; it needs an independent re-read.

## The minimal counterexample (MC)
- (P1) non-root degrees >= 4; (P2) degree-4 vertices induce a forest (rgplus7_partial.md, reducibility lemma).
- Theorem N4 (k4_n4.md): ecc(r) <= 3. Layers N1, N2, N3 only.
- Theorem "N3 degree 4" (k4_n4.md, lemmas U6, beta .. xi): every N3 vertex has degree exactly 4.
  Both theorems use only (H4): girth >= 5, non-root degrees >= 4, L(r) <= 7.
- Lemma omicron: every component of G[N3] is a tree (P2) of diameter <= 3.

## Reduction
E2S(7) strong (sum over N2 of s <= 4|N2|, valid for every ecc-2 rooted graph with L <= 7) on the ball r + N1 + N2,
plus e_inc(T) = 3|T| + 1 for each component T of G[N3], give
  2m <= 6(n - 1) - 4|N1| - (4|N2| - sum_{N2} s) + 2 c3,     c3 = number of components of G[N3].
So the MC needs  c3 > 2|N1| + (4|N2| - sum_{N2} s)/2.  RG+(7) follows from any proof that this fails.
Equivalent degree form: sum_{N2} (deg - 5) <= 4|N1| + 2|N3|.

## What is open
- An upper bound on c3: at most two last-layer components per N1 vertex, after using the E2 slack. Natural route:
  an RG+(6)-style Lemma B for N2 vertices of degree >= 6 (they end no induced 7-path) and a discharging that merges
  the E2 discharging (s = 5 donors, s = 3 receivers) with the N3 deficits (each child y gives (k(y) - 2)/k(y)).
- The cleaner claim (K4) (non-root degrees >= 4 force an induced 8-vertex path from r): under (H4) we now know depth
  <= 3 and N3 degrees = 4. Left: N3 empty, and no ecc-2 core with s >= 3 at L <= 7. Local analysis of a degree-4 N3
  vertex with 4 up-neighbours finds consistent configurations, so a global argument is needed.
