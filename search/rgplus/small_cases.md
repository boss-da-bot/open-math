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
