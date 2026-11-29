# RG+ for small L (paper proofs, 2026-11-29)

Setting: R finite, connected, no triangle and no 4-cycle (girth >= 5), root r, every vertex other than r has
degree >= 2. L(r) = most vertices of an induced path starting at r. N_i = vertices at distance i from r.
RG+ (conjecture): 2m <= (L(r) - 1)(n - 1), strictly. Data suggest the stronger 2m <= (L - 1)(n - 1) - |N1|.

Basic facts (girth 5): N1 is independent; every vertex of N2 has exactly one neighbour in N1 (its parent);
a shortest path from r is induced. Blocking rule: if P = r ... y is an induced path with k vertices and z is a
neighbour of y off P that does not extend P, then z is adjacent to a vertex of P at position <= k - 3 (position
1 = r), because adjacency to position k - 1 is a triangle and to position k - 2 is a 4-cycle; two such z cannot
share that vertex (4-cycle). So if L(r) = l, the ends of l-vertex paths have all other neighbours adjacent to
positions 1..l-3.

Eccentricity: ecc(r) <= l - 2. A vertex y at distance l - 1 ends a shortest (induced) path with l vertices; its
other neighbours lie at distance >= l - 2 and cannot be adjacent to positions 1..l-3 (distance <= l - 4), so
deg(y) = 1, contradiction.

## L(r) <= 3
Then N2 is empty (a vertex x of N2 with parent p has a neighbour y != p, and r p x y is induced), so every N1
vertex has degree 1, so R = {r}. Vacuous for n >= 2.

## L(r) = 4:  2m = 3(n - 1) - |N1|  (so 2m < 3(n - 1))
ecc(r) <= 2. Take x in N2 with parent p and a neighbour y != p (exists, deg x >= 2). y is not in N1 (unique
parent), y is not adjacent to p (triangle), so r p x y is induced and maximal: every neighbour z != x of y is
adjacent to r (position 1), i.e. z in N1, so z is y's parent. Hence deg(y) = 2 with N(y) = {parent, x}, and by
symmetry deg(x) = 2. So G[N2] is a perfect matching and every N2 vertex has degree 2.
Edges: |N1| (r to N1) + |N2| (parents) + |N2|/2 (matching). 2m = 2|N1| + 3|N2| = 3(n - 1) - |N1|.

## L(r) = 5:  2m <= 4(n - 1) - |N1| - |A|  (so 2m < 4(n - 1))
ecc(r) <= 3, layers N1, N2, N3. Edges only r-N1, N1-N2 (one per N2 vertex), N2-N2, N2-N3, N3-N3.
(a) x in N3 with an N3 neighbour z, a an N2 neighbour of x with parent p: r p a x z is induced (z in N3 is not
    adjacent to r, p; z adjacent to a is a triangle), so the other neighbours of z are adjacent to r or p; z has no
    N1 neighbour, so N(z) = {x, w} with w a child of p. Symmetrically N(x) = {z, a}. So the N3 vertices with an N3
    neighbour (set A) have degree 2, one N2 neighbour, and pair up (|A|/2 edges inside N3).
(b) x in N3 \ A (set B) has t_x >= 2 neighbours a_1..a_t, all in N2, with distinct parents p_i (same parent is a
    4-cycle). For i != j, r p_j a_j x a_i is induced, so N(a_i) is inside {x, p_i, one child of p_j}. If t_x >= 3,
    using two different j gives N(a_i) = {x, p_i}: these a_i have degree 2 and belong to x alone.
(c) a in N2 with N2 neighbours b_1..b_s (distinct parents q_i, all different from a's parent). For i != j,
    r q_j b_j a b_i is induced, so N(b_i) is inside {q_i, a, one child of q_j}; in particular b_i has no N3
    neighbour. If s >= 3, every b_i has N(b_i) = {q_i, a}.
Count: n - 1 = |N1| + |N2| + |A| + |B|, m = |N1| + |N2| + e22 + |A|/2 + |A| + sum_B t_x. The claim is
equivalent to 2 e22 + 2 sum_B (t_x - 2) <= 2|N2|. Charging: an N2-N2 edge ab gives 2 to its endpoint of degree 2
if exactly one endpoint has degree 2, else 1 to each; x in B with t_x >= 3 gives 2(t_x - 2)/t_x < 2 to each a_i.
Every N2 vertex receives at most 2: by (c), a vertex with s >= 3 receives 0 from N2 edges; with s <= 2 it
receives at most 2; a vertex charged by (b) has N(a) = {x, p}, so s = 0. Done.

Checked by computer (search/g5avg/l45check.c) on every rooted graph n <= 16: L = 4 equality holds,
L = 5 bound holds (min slack 3).

## Consequence: G5 for avgdeg <= 5
G connected, girth >= 5, min degree >= 2, D = ceil(avgdeg) <= 5, x of maximum degree (>= D). If D = 2, G is a
cycle of length >= 5. If D = 3, x u w z is an induced path for any non-backtracking walk (girth 5). If D = 4 (5),
the L = 4 (5) case with root x gives L(x) >= 5 (6), since otherwise 2m < 3n (4n), avgdeg < 3 (4). The blocking
rule then extends the path at x (x has >= D - 1 neighbours besides p2, at most D - 2 blocked): an induced path
with D + 2 >= avgdeg + 2 vertices. Graphs with a cycle and leaves reduce to the 2-core (deleting a leaf does
not lower avgdeg when m >= n).
For 133 this gives: triangle-free, C4-free graphs of radius 2 with l = avgdeg <= 5 satisfy path >= rad + l
(only l <= 4 was covered before). Not yet in Lean.

## Reduction lemma (any l >= 5)
Let (R, r) be a counterexample to RG+ for a fixed l (2m > (l - 1)(n - 1), L(r) <= l) with n minimal. Then every
vertex other than r has degree >= 3 and > (l - 1)/2.
- Degree 2: take a maximal thread T = v_1..v_t of non-root degree-2 vertices, attached to u and w.
  If u != w and R - T stays connected, delete T: t vertices, t + 1 edges, 2(t + 1) <= (l - 1)t for l >= 5, u and
  w keep degree >= 2, and L does not grow (induced subgraph). If R - T splits, split R into the side R_u that
  contains r and the piece T + R_w + u, rooted at u: an induced path from u in the piece extends a shortest r-u
  path (no edges between the two sides except u v_1), so its L is <= l; apply minimality to both parts and add.
  If u = w (T + u is a cycle of length >= 5, so t >= 4): delete T, and if u drops to degree 1, also u and the
  leaf chain this creates; every deletion here costs at most (l - 1)/2 edges per vertex.
- Degree 3 <= d <= (l - 1)/2 (only for l >= 7): delete v; neighbours have degree >= 3, so they keep >= 2. Pieces
  of R - v not containing r are rooted at v and handled by minimality the same way.
So for l = 5, 6 it suffices to treat non-root minimum degree >= 3.

l = 5 again, short: with non-root degrees >= 3, (a) and (b) above force N3 to be empty, (c) forces every N2 vertex
to have exactly 2 neighbours in N2, so 2m = 2|N1| + 4|N2| = 4(n - 1) - 2|N1|.

## l = 6 (partial, non-root degrees >= 3)
ecc(r) <= 4. Proven so far:
- Every N4 vertex y has exactly 3 neighbours, all in N3. Each of them has degree 3, its other two neighbours are in
  N2, and it is adjacent to no other N4 vertex. (A neighbour z of y off a chain r p a x y ends the maximal path
  r p a x y z, so N(z) = {y, a child of p, a neighbour of a}; comparing three chains forces the parents to
  differ and caps deg(y) at 3.)
- Every N3 vertex has at most 4 neighbours in N2, and every N2 vertex has at most 4 neighbours in N2. (Index
  argument: a third neighbour u of a_i must end maximal 6-paths for all but one other index j, and a vertex can be
  adjacent to at most one p_j and one a_j without a 4-cycle.)
Charging with c(v) = up-degree + half the same-layer degree: N1 = 1, N2 = 1 + s/2, the N4 groups average 9/4.
The open part is N3 vertices with no N4 neighbour and N2 vertices with s = 3, 4. Random maximal rooted graphs
(search/g5avg/rgrand.c, n <= 30) reach only 2m/(n - 1) = 3.43 (l = 6) and 3.72 (l = 7) against bounds 5 and 6,
so RG+ looks loose for l >= 6; the tight cases are l = 4 (pentagon matchings) and l = 5 (Petersen, 3.33).

## General reducibility lemma (any l >= 5), replaces the case list above
Minimal counterexample (R, r) to RG+(l). Let X be a set of non-root vertices such that every vertex outside
X + r keeps >= 2 neighbours outside X, and e_inc(X) (edges with an end in X) <= (l - 1)|X| / 2. Then R is not a
counterexample. Proof: K_0 = component of r in R - X is in the class and smaller, so 2e(K_0) <= (l - 1)(|K_0| - 1).
Any other component K has a vertex k closest to r, at distance d >= 2, reached through some x in X; the prefix of a
shortest r-x path touches K only at x, so K + x rooted at x has L <= l - (d - 1) <= l - 1, is in the class, and is
smaller: 2e(K + x) <= (l - 1)|K|. Summing, 2m <= (l - 1)(n - 1 - |X|) + 2 e_inc(X) <= (l - 1)(n - 1).
Consequences for l = 6 (bound 2.5 edges per removed vertex):
- no non-root vertex of degree <= 2 (threads, single vertices);
- no two adjacent degree-3 vertices (5 edges for 2 vertices; the other neighbours lose <= 1 each, no triangle);
- no vertex of degree 4 with >= 3 degree-3 neighbours, no vertex of degree 5 with 5 degree-3 neighbours;
- so N4 is empty (each N4 vertex has degree 3 with degree-3 neighbours), ecc(r) <= 3.

## Depth lemma (any l >= 5): a minimal counterexample has ecc(r) <= l - 3
(2026-11-29 02:10 CET, paper proof.) ecc(r) <= l - 2 always. Let h = l - 2 and y a vertex at depth h in a minimal
counterexample (non-root degrees >= 3 by the lemma above).
- y has no neighbour at depth h: if z were one, r ... y z is an induced l-path, so it is maximal and every other
  neighbour of z is adjacent to a path vertex at position <= l - 3 (depth <= h - 2); a neighbour of z has depth
  >= h - 1, so it can only be adjacent to the depth h - 2 vertex of the path. So deg(z) <= 2, contradiction.
- So y has t = deg(y) >= 3 up-neighbours x_1..x_t. For i != j, r ... x_j y x_i is an induced l-path (x_i adjacent
  to the parent of x_j would close a 4-cycle), so it is maximal. Every other neighbour w of x_i is adjacent to a
  path vertex of depth <= h - 2, so w has depth h - 2 or h - 1 and is adjacent to the path vertex of depth h - 3 or
  h - 2. Hence deg(x_i) <= 3 and y is the only neighbour of x_i at depth h.
- X = {y, x_1, .., x_t}: e_inc(X) <= t + 2t = 3t, |X| = t + 1, and no two x_i share a neighbour (4-cycle through
  y), so outside vertices lose at most one neighbour. 3t <= (l - 1)(t + 1)/2 holds for every t when l >= 7, and
  for t <= 5 when l = 6 (there t <= 3 by the chain comparison above). For l = 5 the x_i even have degree 2.
So the reducibility lemma removes X, and depth l - 2 is empty. For l = 6 the bottom layer is N3.

## l = 6 bottom layer N3, a small rigidity lemma
If an N2 vertex a has k children that all have degree 3 with both other neighbours in N2, then k <= 2.
Proof: for children x_i, x_j with N(x_i) = {a, c_i, w_i}, the path r pi(c_i) c_i x_i a x_j is induced (pi(c_i) is
not the parent of a, else a 4-cycle), so it is a maximal 6-path and the two other neighbours of x_j are a child of
pi(c_i) and a neighbour of c_i. Doing the same with w_i gives {pi(c_j), pi(w_j)} = {pi(c_i), pi(w_i)} = {P, Q}, and
the Q-child of x_j is adjacent to the P-child of every other x_i. Two such P-children plus P close a 4-cycle.
This is the kind of local rigidity the discharging needs; the full l = 6 discharging is still open.

## l = 6: degree form and the case N3 empty (2026-11-29 02:50 CET, paper proof)
Degree form of RG+(l): since deg(r) = |N1|, RG+ says sum over v != r of (deg(v) - (l - 1)) <= -|N1|. So it would
follow at once if every non-root vertex had degree <= l - 2, and vertices of degree <= l - 2 pay for the rest.
For l = 6 the engine is: a vertex at position 6 of an induced 6-path from r ends a maximal path, so it has degree
<= 4. Hence a vertex of degree >= 5 is never at position 6.

Lemma (l = 6, minimal counterexample, N3 empty). Every N2 vertex has at most 3 neighbours in N2. Hence
2m = 2|N1| + 2|N2| + sum s(a) <= 2|N1| + 5|N2| < 5(n - 1), so a minimal counterexample has N3 nonempty.
Proof. With N3 empty every N2 vertex a has degree 1 + s(a), so s >= 2. Let w in N2 with s(w) >= 4, P = pi(w),
neighbours u_1..u_s in N2 (distinct parents q_i, none equal to P).
(1) For any H-path w u b a in N2 (H = graph on N2), r pi(a) a b u w is an induced 6-path unless pi(a) = P (every
other chord closes a triangle or a 4-cycle). w has degree >= 5, so it is never at position 6: every such a is a
child of P. b has at most one neighbour among the children of P (4-cycle), so s(b) = 2, N_H(b) = {u, a_b} with
a_b a child of P.
(2) Fix b in N_H(u_i) - w (exists as s(u_i) >= 2). For j != i, r q_j u_j w u_i b is induced unless b is a child of
q_j, and then b ends a maximal path, so a_b is adjacent to q_j or u_j; a_b is a child of P != q_j, so a_b ~ u_j.
b is a child of at most one q_j, so with s(w) >= 4 there are two indices j, k with a_b ~ u_j, u_k, and
w u_j a_b u_k is a 4-cycle. Contradiction.
