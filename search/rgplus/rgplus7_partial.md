# RG+(7) (any root): minimal-counterexample structure (paper, partial, 03:51 CET)

Setting as in rgplus6_proof.md: (R, r) connected, girth >= 5, non-root degrees >= 2, L(r) <= 7; claim
2m <= 6(n - 1). (R, r) a counterexample with n minimal. Status: partial, not in Lean.

## Reductions (Step 1 of rgplus6_proof.md with ratio (l - 1)/2 = 3)
(P1) Non-root degrees >= 4: peel non-root vertices of current degree <= 3 one at a time; each removes <= 3 edges,
     the rest keeps non-root degrees >= 4 >= 2, and the reducibility lemma applies (e_inc(X) <= 3|X|).
(P2) Non-root vertices of degree 4 induce a forest: a cycle Y of them has e_inc = 4|Y| - |Y| = 3|Y|; then peel as
     in (P1).
(P3) Adjacent degree-4 pairs are NOT reducible (e_inc = 7 > 6), unlike RG+(6).

## Depth
End rule (E): an induced 7-path from r is maximal; its end has its other neighbours touching distinct vertices
among positions 1..4. So deg(end) <= 5 and a vertex of degree >= 6 never ends an induced 7-path.
(D1) No vertex at depth >= 6: its shortest path is an induced 7-path (or longer), and at depth 6 its other
     neighbours (depth >= 5) touch nothing at depth <= 3, so its degree would be 1.
(D2) No vertex at depth 5. First, a depth-5 vertex y has no depth-5 neighbour z: (shortest path to y) z is an induced
     7-path (z is not adjacent to the depth-4 vertex, triangle, nor to depth <= 3), and z's other neighbours (depth
     >= 4) can only touch the depth-3 vertex, so deg(z) <= 2. So y has t = deg(y) >= 4 neighbours x_1..x_t at
     depth 4. For i != j and a shortest path r p_j a_j b_j x_j, the path r p_j a_j b_j x_j y x_i is induced
     (x_i ~ b_j is a C4 through y, x_i ~ x_j a triangle), so the neighbours of x_i other than y touch distinct
     vertices among r, p_j, a_j, b_j. Neighbours of x_i lie at depth >= 3, so they can only touch a_j (from depth 3)
     or b_j (from depth 3 or 4): deg(x_i) <= 3, against (P1).
So the MC has ecc(r) <= 4: layers N1, N2, N3, N4.

## Degree form
Sum over N1 of degrees = |N1| + |N2|, so 2m <= 6(n - 1) iff
  Phi := sum_{N2} (deg - 5) + sum_{N3 u N4} (deg - 6) <= 4|N1|.
The E2 part (N3 empty) is E2-RG+(7) (e2_rgplus7_proof.md; there even sum_{N2}(deg - 5) <= 0).
Plan (as in RG+(6)): (A) N4 vertices have degree <= 5; (B) N3 vertices: bound or pass deficits up; (C) N2 vertices
of large degree are rare and have low-degree surroundings; then discharging. Not done.
