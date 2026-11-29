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
(2026-11-29 02:05 CET, paper proof.) ecc(r) <= l - 2 always. Let h = l - 2 and y a vertex at depth h in a minimal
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

## l = 6: degree form and the case N3 empty (2026-11-29 02:11 CET, paper proof)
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

## RG+(6) is proved (paper proof, 2026-11-29 02:18 CET)
Statement: (R, r) connected, girth >= 5, non-root degrees >= 2, L(r) <= 6  =>  2m <= 5(n - 1).
Take a minimal counterexample. By the lemmas above: non-root degrees >= 3, no two adjacent non-root degree-3
vertices, ecc(r) <= 3 (layers N1, N2, N3), every N2 vertex has exactly one N1 neighbour (its parent pi).
Notation: for a in N2, S(a) = neighbours in N2, D(a) = neighbours in N3 (children), C(p) = children of p in N1;
for y in N3, U(y) = neighbours in N2, S(y) = neighbours in N3. A vertex at position 6 of an induced 6-path from r
ends a maximal path, so its other neighbours touch distinct path vertices among positions 1..3 and its degree is
<= 4. Every "path is induced" claim below is checked chord by chord: each chord closes a triangle or a 4-cycle,
or joins depth classes that differ by 2, except the ones named.
Degree form: 2m = |N1| + sum_{v != r} deg(v), and sum over N1 of (deg - 5) = |N2| - 4|N1|, so 2m <= 5(n - 1) iff
  Phi := sum_{a in N2} (deg(a) - 4) + sum_{y in N3} (deg(y) - 5) <= 3|N1|.

Lemma A. Every y in N3 has degree <= 4.
Suppose deg(y) >= 5, so y is never at position 6. Then:
(a1) x in U(y), b in S(x): S(b) = {x}  [else r pi(a) a b x y is induced, a in S(b) - x].
(a2) x in U(y), y'' in D(x) - y: U(y'') = {x}  [else r pi(c) c y'' x y, c in U(y'') - x].
(b1) z in S(y), c in U(z): S(c) is empty  [else r pi(a) a c z y].
(b2) z in S(y): S(z) = {y}  [else r pi(c') c' z' z y, z' in S(z) - y, c' in U(z')].
If z in S(y) exists: deg(z) >= 3 gives two up-neighbours c_1, c_2. Fix x in U(y). If some c = c_i is not a child
of pi(x), r pi(x) x y z c is induced (c not ~ x by (b1)), so c's children other than z are children of x, at most
one; deg(c) >= 3 forces D(c) = {z, e} with e in D(x) - y and U(e) containing c, against (a2). So c_1, c_2 are both
children of pi(x): 4-cycle. Hence S(y) is empty and t = |U(y)| = deg(y) >= 5. For x_i in U(y) and a neighbour u of
x_i other than y and its parent: if u in D(x_i), (a2) leaves u only N3 neighbours besides x_i, and for each j != i
the induced path r p_j x_j y x_i u makes each of them adjacent to x_j; two indices j give a 4-cycle, so deg(u) = 1.
If u in S(x_i), (a1) gives N(u) = {pi(u), x_i} + D(u); for every j != i with u not a child of p_j, the induced
path r p_j x_j y x_i u puts D(u) inside D(x_j); t >= 5 leaves two such j, a 4-cycle unless D(u) is empty, so
deg(u) = 2. Either way deg(u) < 3, so deg(x_i) = 2. Contradiction.

Lemma B. If w in N2 has degree >= 5, then deg(w) = 5, |S(w)| = |D(w)| = 2 and both children have degree 3.
Let P = pi(w); w is never at position 6, which gives (each by the 6-path in brackets):
F1 u in S(w), b in S(u) - w: S(b) - u lies in C(P)   [r pi(a) a b u w]
F2 u in S(w), y' in D(u): U(y') - u lies in C(P)     [r pi(c) c y' u w]
F3 y in D(w), x' in U(y) - w: S(x') lies in C(P)     [r pi(b) b x' y w]
F4 y in D(w), z in S(y): U(z) lies in C(P), so U(z) = {c_z} is a single child of P.
(i) Every child y of w has |U(y)| >= 2. If U(y) = {w}, y has lateral z_1, z_2 with distinct c_1, c_2 in C(P), and
r P c_1 z_1 y z_2 is induced, so N(z_2) = {y, c_2, z'} with z' ~ c_1. deg(z_1) = 3 too. If |S(y)| = 2 then y and
z_1 are adjacent degree-3 vertices; if |S(y)| >= 3 the path through c_3 forces z' ~ c_3 as well, a 4-cycle P c_1 z' c_3.
(ii) |D(w)| <= 2, and if it is 2 both children have degree 3. For children y_k != y_k' pick x'_k in U(y_k) - w,
Q_k = pi(x'_k) != P. r Q_k x'_k y_k w y_k' is induced, so y_k' has degree 3 with one neighbour in C(Q_k) and one
adjacent to x'_k. With three children, the two readings for y_1 (from k = 2, 3) either put one vertex next to two
children of the same Q, or put a child of Q_3 into S(f) for some f in U(y_1) - w, against F3.
(iii) If |S(w)| >= 2 then the u_i in S(w) have no children: for y' in D(u_i) and j != i, r q_j u_j w u_i y' is
induced (q_j = pi(u_j)); by F2 the other N2 neighbours of y' are children of P, which touch neither q_j nor u_j,
so deg(y') <= 2. So each u_i has some b in S(u_i) - w, and if b is not a child of q_j, r q_j u_j w u_i b is induced
and (F1, D(u_j) empty) leaves N(b) = {pi(b), u_i}. So b is a child of every q_j, j != i, and |S(w)| <= 2.
Since |S(w)| + |D(w)| = deg(w) - 1 >= 4, (ii) and (iii) give |S(w)| = |D(w)| = 2.

Discharging. Each y in N3 sends (5 - deg(y))/|U(y)| >= 0 (Lemma A) to each up-neighbour. N3 vertices end at 0.
An N2 vertex of degree <= 4 ends <= 0. An N2 vertex of degree >= 5 has degree 5 and two degree-3 children with at
most 3 up-neighbours each, so it ends at <= 1 - 2(2/3) < 0. Hence Phi <= 0 < 3|N1|, so 2m < 5(n - 1): the minimal
counterexample does not exist. RG+(6) holds.

Consequence: G5 holds for avgdeg <= 6 (same argument as for 5: with D = 6 and x of maximum degree, L(x) <= 6 would
give avgdeg < 5). For 133: triangle-free, C4-free graphs of radius 2 with l = avgdeg <= 6 satisfy path >= rad + l.
Not in Lean. Small-graph data cannot stress Lemmas A and B (rooted graphs with L <= 6 and non-root degrees >= 3
are very rare for n <= 16: 8 in total), so the check is by careful reading only; l6lem.c and rglem.c run the
lemma statements on what data exists, with no failures. l6local.c tests local forms (deg >= 5 at depth 3, or at
depth 2 without the (2,2) shape, forces a low-degree vertex or adjacent degree-3 pair within distance 2) on all rooted
graphs n <= 15: 116 + 753 premises, no failures, but every premise had such an escape, so this is weak evidence.

## l = 7 in progress (paper, 2026-11-29 02:25 CET)
Minimal counterexample: non-root degrees >= 4, ecc <= 4 (N1..N4). Position-7 vertices have degree <= 5.
Degree form target: Phi7 = sum_{N2}(deg - 5) + sum_{N3}(deg - 6) + sum_{N4}(deg - 6) <= 4|N1|.
Lemma A7 (proved). Every y in N4 has degree <= 5.
If deg(y) >= 6, y is never at position 7, i.e. no induced 6-path from r ends at a neighbour of y (y cannot be
adjacent to its first 4 vertices without a 4-cycle or a depth jump). Notation as for l = 6, one layer down.
- s(y) >= 1, z in S(y): S(z) = {y} [r pi(e) e c z' z y]; for c in U(z): S(c) empty [r pi(e') e' b' c z y] and every
  e in U(c) has S(e) empty [r pi(f) f e c z y]. Fix x in U(y), a in U(x), p = pi(a). For c in U(z) not a child of
  a, r p a x y z c is induced, and c's other neighbours fit only the slots p (a child of p) and x (an up-neighbour
  or child of x): deg(c) <= 3. So U(z) lies in D(a), |U(z)| <= 1, deg(z) <= 2. Contradiction, so S(y) is empty.
- s(y) = 0, t = deg(y) >= 6, U(y) = {x_1..x_t}. For x in U(y): other children of x have U = {x}
  [r pi(x') ... x' y' x y]; for e in U(x): its laterals f have S(f) = {e} and its other children c have U(c) = {e}
  [r pi(g) g f e x y, r pi(q) q c e x y]; for b in S(x): S(b) = {x} and the up-neighbours of b have no laterals.
  Using the path r p_j a_j x_j y x_i u (a_j any up-neighbour of x_j): D(x_i) = {y} (a child u would have degree
  <= 2), S(x_i) is empty (a lateral u would need every a_j as an up-neighbour, against the rule for x_j), so
  |U(x_i)| >= 3 for every i. For e in U(x_i), if for some j and a in U(x_j) e is neither a child of pi(a) nor
  adjacent to a, the path puts e at position 7 and its neighbours fit only pi(e), one child of pi(a) and one
  member of U(x_j), and the second forces s(e) = 1: deg(e) <= 3. So for every j and every a in U(x_j), e is a
  child of pi(a) or adjacent to a; e is adjacent to at most one a in U(x_j) (4-cycle), so two a, a' in U(x_j)
  share e's parent: 4-cycle. Contradiction.
Still open for l = 7: the N3 and N2 lemmas and the discharging.
Partial Lemma B7 (proved, 02:30 CET). Let x in N3 with deg(x) >= 6 (so x is never at position 7). Then
(1) every child y of x has |U(y)| >= 2 (if U(y) = {x}, y has >= 3 laterals z_i, each up c of z_i has a single
    up in U(x), and r pi(e_1) e_1 c_1 z_1 y z_2 leaves z_2 only 2 slots: deg(z_2) <= 3);
(2) |D(x)| <= 1 (for children y_k, y_k', r pi(e) e x'_k y_k x y_k' gives deg(y_k') <= 3);
(3) if |S(x)| >= 2 the laterals b_i have no children (r pi(e_j) e_j b_j x b_i v, v in D(b_i): deg(v) <= 3), and a
    lateral v of b_i other than x must be a child of every up-neighbour of every other b_j;
(4) |S(x)| <= 2: with three laterals, (3) gives S(b_i) = {x} (else r pi(e_k) e_k v e_j b_j x), so |U(b_i)| >= 3;
    an up f of b_i is blocked by at most 2 of the >= 3 ups of b_j, so f has degree 4 with one lateral in U(b_j) and
    one in U(b_k), and r pi(f_1) f_1 f f_2 b_j x then needs f_1 ~ x: a triangle.
So |U(x)| >= 3. Remaining for B7: the up-neighbour class, then the N2 lemma and the discharging.
Lemma B7 continued (proved, 02:34 CET). x in N3 with deg(x) >= 7 (so |U(x)| = t >= 4, ups e_i with parents p_i):
(5) For a child c != x of an up e_i: D(c) is empty (r p_j e_j x e_i c w puts w at position 7 with 2 slots),
    S(c) is empty (a lateral g of c must be a child of every e_j, j != i, using Type IV: an up of g that is a
    child of p_j must be in U(x), so it is e_j), so c has >= 3 further ups h; each h is a child of one p_k, a
    lateral of one e_l, and unblocked for the remaining j, which forces t <= 4 and N(h) = {p_k, c, e_l, alpha}.
    Then r p_k h c e_i x puts x at position 6, a child of x would sit at position 7 with one slot, so D(x) is
    empty and deg(x) <= 4 + 2: contradiction. So no up of x has another child.
(6) Then every up has >= 2 laterals f; each f has no children (a child would have to be a child of two e_j) and
    >= 2 laterals g != e_i, and r pi(g) g f e_i x puts x at position 6, so again D(x) is empty. Counting the
    blocked / unblocked roles of g over the indices j gives t <= 5.
So every N3 vertex has degree <= 7, and degree 7 forces |U| = 5, |S| = 2, no children, ups with laterals only.
"Type I-IV" = the four ways a 7-path can reach x through an up e_i (lateral-lateral-lateral, lateral-child-up,
child-up-lateral, child-lateral-up); each forces its third vertex into U(x) or into C(pi(e_i)).

## Where the method stands (02:50 CET)
- The l = 6 proof works because a vertex at position l of an induced l-path has only l - 3 "slots" (path vertices
  its other neighbours may touch), a minimal counterexample has non-root degree >= floor((l - 1)/2) + 1, and each
  "never at position l" fact kills one slot. Slack = slots - (min degree - 1): l = 6: 3 - 2 = 1, l = 7: 4 - 3 = 1,
  l = 8: 5 - 3 = 2, l = 9: 6 - 4 = 2, l = 10: 7 - 4 = 3. So l = 7 is the last case where the same local argument
  has slack 1; from l = 8 on each lemma needs more killed slots, and a uniform proof needs a new idea.
- Slots also shrink with depth: a vertex at depth k only touches path vertices of depth k - 2 .. k + 2, which is
  why the bottom-layer lemmas (N3 for l = 6, N4 for l = 7) are short for every l.
- l = 7 status: N4 degrees <= 5 (proved), N3 degrees <= 7 with a rigid degree-7 shape (proved). Missing: an N2
  lemma (degree >= 6) and the discharging. The l = 6 child lemma used "no two adjacent degree-3 vertices"; for
  l = 7 there is no such reduction (two adjacent degree-4 vertices carry 7 > 6 edges), so the N2 lemma probably
  needs compensation instead of a contradiction.
- Radius-2 shortcut (root at the centre): if some centre has degree >= ceil(avgdeg), G5 for that graph follows
  from RG+ restricted to roots of eccentricity 2 (extend at the centre). Every member of the rad-2 family has this
  property (centre degree D = 6..20 > avgdeg). RG+ for ecc(r) <= 2 is a cleaner target (one layer N2 below N1,
  reductions with X inside N2 keep the class), but it still needs average-degree control of G[N2].
