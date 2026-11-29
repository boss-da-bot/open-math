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

## The last layer N4 (03:54 CET)
Notation: for x in N3, U(x) = N2-neighbours, S(x) = N3-neighbours, D(x) = N4-neighbours; for y in N4, U(y) = N3-
neighbours, S(y) = N4-neighbours.
(L2) G[N4] is a matching. If y z t is a path in N4, take x in U(y), a in U(x), p = pi(a): r p a x y z t is induced
     (t ~ x is a C4, z ~ x a triangle), and t's other neighbours (in N3 u N4) can only touch a or x: deg(t) <= 3.
     So every y in N4 has |U(y)| >= 3.
(L1) Every x in N3 has |D(x)| <= 1. Let y in D(x), x' in U(y) - x, a in U(x), p = pi(a); x' is not adjacent to a
     (C4 a x y x'). For t in D(x') - y, r p a x y x' t is induced (t ~ x is a C4) and t can only touch a or x:
     deg(t) <= 3. So D(x') = {y} for every x' in U(y) (each y has |U(y)| >= 2).
Lemma A7. Every y in N4 has degree <= 5.
Proof. Let deg(y) >= 6, so y ends no induced 7-path and k = |U(y)| >= 5; U(y) = {x_1..x_k}, D(x_i) = {y}.
Step 1: no x_i has an N3-neighbour. Let u in S(x_i). For j != i and a in U(x_j) with u not ~ a, the path
  r pi(a) a x_j y x_i u is induced (u ~ x_j is a C4 through y), so u's other neighbours touch distinct vertices among
  pi(a), a, x_j (r is out of reach from N3): deg(u) = 4 and some neighbour of u touches x_j. Call j valid if such
  an a exists. For invalid j every N2-neighbour of x_j is adjacent to u, so x_j has exactly one, a_j, and u ~ a_j.
  The vertices touching x_j (one for each valid j) and the a_j (one for each invalid j) are k - 1 distinct
  neighbours of u other than x_i (one vertex adjacent to x_j and x_j' gives a C4 through y), so a valid j gives
  deg(u) >= k >= 5 > 4.
  Hence all j != i are invalid. For distinct j, j' != i the path r pi(a_j) a_j u x_i y x_j' is induced; x_j' has
  neighbours y, a_j' (adjacent to u) and N3-neighbours, which can only touch a_j (u is already touched by a_j', and
  pi(a_j) is out of reach from N3): deg(x_j') <= 3. Contradiction.
Step 2: so each x_i has U(x_i) = N(x_i) - y, of size >= 3. Fix u in U(x_i).
  (i) Every N3-neighbour e of u has U(e) = {u}: for a in U(e) - u, r pi(a) a e u x_i y is induced (pi(a) = pi(u) is a
      C4 a e u pi(u); a ~ x_i is a C4 a x_i u e; e ~ y is a C4 e y x_i u) and would end at y.
  (ii) Every N2-neighbour e of u has S(e) = {u}: for a in S(e) - u, r pi(a) a e u x_i y is induced (pi(a) = pi(u)
      is a C4 pi(u) a e u) and would end at y.
  For j != i pick a in U(x_j) with a not ~ u and pi(a) != pi(u) (x_j has >= 3 N2-neighbours, at most one of each
  kind by C4). Then r pi(a) a x_j y x_i u is induced, so u's other neighbours touch distinct vertices among
  r, pi(a), a, x_j. pi(u) takes r; by (i) an N3-neighbour of u touches none of pi(a), a, x_j (x_j has no
  N3-neighbour by Step 1); by (ii) an N2-neighbour of u touches pi(a) or x_j but not a. With deg(u) >= 4, u has
  exactly two neighbours besides x_i and pi(u): one in C(pi(a)) and one in U(x_j). That holds for each of the
  k - 1 >= 4 indices j, and the U(x_j)-neighbours differ for different j (C4 through y): contradiction. QED.

## The root (03:59 CET)
(Q1) deg(r) >= 2: if N1 = {P}, R - r rooted at P has L <= 6, so RG+(6) gives 2(m - 1) <= 5(n - 2), and
     5(n - 2) + 2 <= 6(n - 1). (In general RG+(l - 1) gives RG+(l) at roots of degree 1.)
(Q2) The root is unbalanced: if R - N[r] is connected and deg(r) = a >= 3, then
     |N2| > a(a - 2) + (a - 6)|N3 u N4|/2 (else rooted_class_deletion.md with RG+(5) gives RG+(7) at r).

(Q3) Per-class form (04:01 CET). Without averaging, the rooted class deletion bound reads, for every P in N1 (F = R - N[r]
     connected): 2e(F) <= 4(|W| - |C(P)|) + 2 sum_{C(P)} deg_F. Comparing with the target 2e(F) <= 4a + 4|N2| + 6|N3 u N4|,
     the MC must have, for EVERY P in N1,
        sum_{y in C(P)} (deg(y) - 3) > 2a + |N3 u N4|.
(Q4) Parent-rooted form: R_P = R - r - (N1 - P) rooted at P has L <= 6, so RG+(6) gives 2|C(P)| + 2e(F) <= 5|W|; the MC
     must have |N2| > 4a + |N3 u N4| + 2 max_P |C(P)|.
These are necessary conditions on the MC root, not a contradiction yet. Also: the RG+(6) proof actually shows
Phi_6 := sum_{N2}(deg - 4) + sum_{N3}(deg - 5) <= 0 (no |N1| term), so the strong E2 form E2S(6) holds as well.

## Pattern for general l (RG+(l), l >= 7)
The MC has non-root degrees >= 4 (peeling degree <= 3 costs <= 3 <= (l - 1)/2 per vertex), and the depth argument
above works verbatim one level lower each time: a vertex at depth l - 1 has degree 1; at depth l - 2 it has no
same-depth neighbour (that neighbour would reach one slot only) and each of its >= 4 up-neighbours x_i, as the end
of (shortest path to x_j) y x_i, reaches only two slots (the path vertices at depths l - 5, l - 4), so deg(x_i) <= 3.
Hence ecc(r) <= l - 3 in a minimal counterexample to RG+(l) for every l >= 7 (l = 6: ecc <= 3, rgplus6_proof.md).
Whether Lemma A7 generalises (last layer N_{l-3} has degree <= l - 2) is open; its proof uses the slot count of
7-paths specifically.

## Degree form
Sum over N1 of degrees = |N1| + |N2|, so 2m <= 6(n - 1) iff
  Phi := sum_{N2} (deg - 5) + sum_{N3 u N4} (deg - 6) <= 4|N1|.
The E2 part (N3 empty) is E2-RG+(7) (e2_rgplus7_proof.md; there even sum_{N2}(deg - 5) <= 0).
Plan (as in RG+(6)): (A) N4 vertices have degree <= 5; (B) N3 vertices: bound or pass deficits up; (C) N2 vertices
of large degree are rare and have low-degree surroundings; then discharging. Not done.
