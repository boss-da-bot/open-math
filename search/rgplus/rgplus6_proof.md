# RG+(6) and G5 for average degree <= 6: self-contained paper proof

Status: paper proof (2026-11-29, overnight run), not formalised. Lean covers WOWII 133 only for l <= 4.

## Setting
A rooted graph (R, r): R finite, connected, girth >= 5 (no triangle, no 4-cycle), every vertex other than r has
degree >= 2. L(r) = number of vertices of a longest induced path starting at r. n = |V|, m = |E|.
Layers: N_k = vertices at distance k from r. Girth 5 gives: N1 is independent, every vertex of N2 has exactly one
neighbour in N1 (its parent), two children of one parent are non-adjacent and have no common neighbour besides it.

RG+(l): if L(r) <= l then 2m <= (l - 1)(n - 1).

Theorem. RG+(6) holds.

Facts used throughout.
(E) End rule. If Q = q_1 .. q_k (q_1 = r) is an induced path and no induced path from r extends it at q_k, every
    neighbour of q_k other than q_{k-1} is adjacent to some q_i with i <= k - 3 (adjacency to q_{k-1} is a
    triangle, to q_{k-2} a 4-cycle), and distinct such neighbours use distinct q_i (else a 4-cycle). So
    deg(q_k) <= k - 2. When L(r) <= 6, every induced 6-path from r is maximal, so its end has degree <= 4 and its
    other neighbours touch distinct vertices among q_1, q_2, q_3.
(C) Every claim "this path is induced" below is checked chord by chord: each possible chord closes a triangle or a
    4-cycle, or joins layers two apart; the only chords that can exist are named explicitly.

## Step 1. Reducibility lemma (any l >= 5)
Let (R, r) be a counterexample to RG+(l) with n minimal, and X a set of non-root vertices with
 (i) every vertex outside X + r keeps >= 2 neighbours outside X, and (ii) e_inc(X) <= (l - 1)|X|/2,
where e_inc counts edges with at least one end in X. Then we get a contradiction.
Proof. K_0 = component of r in R - X is a smaller member of the class with L <= l: 2e(K_0) <= (l-1)(|K_0| - 1).
Any other component K: let k in K be closest to r, d = dist(r, k) >= 2 (a neighbour of r outside X lies in K_0),
x in X a neighbour of k with dist(r, x) = d - 1, and v_0 = r, .., v_{d-1} = x a shortest path. For an induced path
x k_1 .. k_j in K + x, the walk v_0 .. v_{d-2} x k_1 .. k_j is an induced path of R (a v_i with i <= d - 2 is at
distance <= d - 2 from r, so it is adjacent to no vertex of K). So L_{K+x}(x) <= l - d + 1 <= l - 1, and K + x
rooted at x is a smaller member of the class: 2e(K + x) <= (l - 1)|K|. Every edge of R lies in some K_0, some
K + x, or is incident to X, so 2m <= (l - 1)(n - 1 - |X|) + 2e_inc(X) <= (l - 1)(n - 1).

Consequences for l = 6 (ratio 5/2):
(R1) Non-root degrees are >= 3. Let T = v_1..v_t be a maximal path of non-root degree-2 vertices with outer
     neighbours u, w (T cannot be a whole cycle component, since R is connected and contains r). If u != w, or
     u = w = r, or deg(u) >= 4: X = T, e_inc = t + 1 <= 5t/2. If u = w != r with deg(u) = 3 and third neighbour
     v: X = T + u if v = r or deg(v) >= 3 (e_inc = t + 2 <= 5(t + 1)/2); otherwise v lies on a maximal thread T'
     whose far end w' is not u, and X = T + u + T' has e_inc = t + t' + 2 <= 5(t + t' + 1)/2, with only w' losing
     a neighbour.
(R2) No two adjacent non-root vertices of degree 3: X = {a, b}, e_inc = 5; no outside vertex is adjacent to both.
(R3) ecc(r) <= 3. First ecc(r) <= 4: a vertex at depth 5 ends the induced 6-path given by a shortest path, so by
     (E) its other neighbours touch depth <= 2, impossible at depth 5, and its degree would be 1. Now let y be at
     depth 4. A neighbour z of y at depth 4 ends the induced 6-path (shortest path to y) + z, and its other
     neighbours can only touch the depth-2 vertex of that path, so deg(z) <= 2: impossible. So y has t = deg(y) >= 3
     neighbours x_1..x_t at depth 3. For i != j, (shortest path to x_j) y x_i is an induced 6-path, so the
     neighbours of x_i other than y touch the depth-1 or depth-2 vertex of that path: deg(x_i) = 3, y is its only
     depth-4 neighbour, its other two neighbours are a child of p_j and a neighbour of a_j (a_j = depth-2 vertex,
     p_j = its parent). With t >= 4, two indices j, j' give the "child of p" role to the same neighbour, so
     p_j = p_j', and then the other neighbour is adjacent to a_j and a_j': a 4-cycle. So t = 3, and
     X = {y, x_1, x_2, x_3} has e_inc = 9 <= 10, and no outside vertex is adjacent to two of the x_i.

## Step 2. Notation and the degree form
From now on (R, r) is a minimal counterexample to RG+(6), so non-root degrees are >= 3, (R2) holds, and the
layers are N1, N2, N3. For a in N2: pi(a) its parent, S(a) = neighbours in N2, D(a) = neighbours in N3. For
p in N1: C(p) = its children. For y in N3: U(y) = neighbours in N2, S(y) = neighbours in N3.
Since deg(r) = |N1| and the N1 degrees sum to |N1| + |N2|:
  2m <= 5(n - 1)  iff  Phi := sum_{a in N2} (deg(a) - 4) + sum_{y in N3} (deg(y) - 5) <= 3|N1|.
A vertex of degree >= 5 is never the end of an induced 6-path from r (by (E)).

## Step 3. Lemma A: every y in N3 has degree <= 4
Suppose deg(y) >= 5. No induced 6-path from r ends at y, which gives:
(a1) x in U(y), b in S(x): S(b) = {x}.            [else r pi(a) a b x y, a in S(b) - x]
(a2) x in U(y), y'' in D(x) - y: U(y'') = {x}.     [else r pi(c) c y'' x y, c in U(y'') - x]
(b1) z in S(y), c in U(z): S(c) is empty.          [else r pi(a) a c z y]
(b2) z in S(y): S(z) = {y}.                        [else r pi(c') c' z' z y, z' in S(z) - y, c' in U(z')]
Case S(y) nonempty. Take z in S(y); by (b2) and deg(z) >= 3, z has up-neighbours c_1 != c_2. Fix x in U(y). If
some c_i is not a child of pi(x), then r pi(x) x y z c_i is induced (c_i is not adjacent to x by (b1)), so by (E)
the neighbours of c_i other than z touch distinct vertices among r, pi(x), x. They are pi(c_i) and children of
c_i (no laterals by (b1)); a child touches neither r nor pi(x), so c_i has at most one more child e, adjacent to x.
deg(c_i) >= 3 forces e to exist, e != y (c_i is not adjacent to y), and e in D(x) - y has c_i in U(e), against
(a2). So c_1, c_2 are both children of pi(x) and adjacent to z: a 4-cycle.
Case S(y) empty. Then |U(y)| = deg(y) >= 5; write U(y) = {x_1..x_t}, p_i = pi(x_i) (distinct). Fix i, and a
neighbour u of x_i other than y and p_i (exists since deg(x_i) >= 3).
- u in D(x_i): by (a2) U(u) = {x_i}, so u's other neighbours are in N3. For j != i the path r p_j x_j y x_i u is
  induced, so each of them is adjacent to x_j; two values of j give a 4-cycle through y. So deg(u) = 1.
- u in S(x_i): by (a1) N(u) = {pi(u), x_i} + D(u). For each j != i with u not a child of p_j, r p_j x_j y x_i u is
  induced, so D(u) has at most one vertex and it lies in D(x_j). u is a child of at most one p_j, so (t >= 5)
  there are two such j, and a vertex of D(u) would close a 4-cycle with x_j, y, x_j'. So deg(u) = 2.
Both contradict non-root degree >= 3, so deg(x_i) = 2: contradiction.

## Step 4. Lemma B: an N2 vertex of degree >= 5 has degree 5, two N2 neighbours and two children of degree 3
Let w in N2 with deg(w) >= 5, P = pi(w); no induced 6-path from r ends at w. The 6-path in brackets would end at w
unless its first non-root vertex is P, so:
F1 u in S(w), b in S(u) - w: S(b) - u lies in C(P).          [r pi(a) a b u w]
F2 u in S(w), y' in D(u): U(y') - u lies in C(P).            [r pi(c) c y' u w]
F3 y in D(w), x' in U(y) - w: S(x') lies in C(P).            [r pi(b) b x' y w]
F4 y in D(w), z in S(y): U(z) lies in C(P); as two children of P cannot share z, U(z) is one child c_z of P.
(i) Every child y of w has |U(y)| >= 2. Suppose U(y) = {w}; then |S(y)| >= 2, say z_1, z_2 with U(z_k) = {c_k},
    c_1 != c_2 (else a 4-cycle y z_1 c z_2), c_k != w. The path r P c_1 z_1 y z_2 is induced, so by (E) N(z_2) - y
    touches distinct vertices among r, P, c_1: c_2 uses P, and at most one more neighbour z' (in N3) uses c_1. So
    deg(z_2) = 3, likewise deg(z_1) = 3. If |S(y)| = 2 then deg(y) = 3 and y z_1 contradicts (R2). If
    |S(y)| >= 3 the same argument with z_3 forces z' ~ c_3 too, and P c_1 z' c_3 is a 4-cycle.
(ii) |D(w)| <= 2, and if |D(w)| = 2 both children have degree 3. For distinct children y_k, y_k' pick x'_k in
    U(y_k) - w (by (i)); Q_k = pi(x'_k) != P (else a 4-cycle). r Q_k x'_k y_k w y_k' is induced, so deg(y_k') = 3,
    with one neighbour in C(Q_k) and one adjacent to x'_k. If there were three children y_1, y_2, y_3: from k = 2
    and k = 3, y_1's two other neighbours {f, g} satisfy f in C(Q_2), g ~ x'_2, and one of them is in C(Q_3), the
    other adjacent to x'_3. If f in C(Q_3) then Q_2 = Q_3 and g is adjacent to two children of Q_2: a 4-cycle.
    If g in C(Q_3) then g is in N2 and f ~ x'_3 makes x'_3 a member of S(f) with f in U(y_1) - w, so by F3
    x'_3 is a child of P, but it is a child of Q_3 != P.
(iii) If |S(w)| >= 2, then |S(w)| = 2 and the two u_i in S(w) have no children. Let u_i, u_j in S(w),
    q_i = pi(u_i) != q_j. For y' in D(u_i), r q_j u_j w u_i y' is induced, so N(y') - u_i touches distinct
    vertices among r, q_j, u_j. An N2 neighbour of y' other than u_i is a child of P by F2, adjacent neither to q_j
    nor to u_j (P c u_j w would be a 4-cycle), so y' has at most one further neighbour (adjacent to u_j): deg(y') <= 2.
    So D(u_i) is empty and u_i has some b in S(u_i) - w. If b is not a child of q_j, r q_j u_j w u_i b is induced;
    b's laterals other than u_i are children of P (F1) and cannot touch q_j or u_j, and a child of b touching u_j
    would be a child of u_j; so N(b) = {pi(b), u_i}, contradiction. Hence b is a child of q_j for every j != i,
    which is impossible with two different j.
Since |S(w)| + |D(w)| = deg(w) - 1 >= 4: if |S(w)| <= 1 then |D(w)| >= 3, against (ii); so |S(w)| >= 2, hence
|S(w)| = 2 by (iii), |D(w)| = 2 by (ii), deg(w) = 5, and both children have degree 3.

## Step 5. Discharging
Each y in N3 has 3 <= deg(y) <= 4 (Lemma A), so its charge deg(y) - 5 is negative; it passes this deficit on,
lowering the charge of each of its up-neighbours by (5 - deg(y))/|U(y)| and raising its own to 0. This moves charge
without changing Phi. Afterwards every N3 vertex has charge 0; an N2 vertex of degree <= 4 has charge
<= 0; an N2 vertex of degree >= 5 has degree 5 and two children of degree 3 with at most 3 up-neighbours each, so its
charge is <= 1 - 2(2/3) < 0. So Phi <= 0 < 3|N1|, i.e. 2m < 5(n - 1), contradicting the choice of (R, r).
(As usual, if N1 were empty R = {r} and there is nothing to prove.)

## Consequences
G5 for avgdeg <= 6: let G be connected with girth >= 5, containing a cycle. Deleting leaves does not lower the
average degree (m >= n) and does not lengthen induced paths, so assume min degree >= 2. Let D = ceil(avgdeg) and x a
vertex of maximum degree (>= D). For D <= 5 see small_cases.md. For D = 6: if L(x) <= 6, RG+(6) with root x gives
avgdeg = 2m/n < 5, false; so L(x) >= 7 = D + 1. Take an induced path on D + 1 vertices with x as its last vertex
(reverse it): x has >= D - 1 neighbours besides its path neighbour, at most D - 2 of them are blocked by (E)-type
counting, so the path extends to D + 2 >= avgdeg + 2 vertices.
WOWII 133 (path >= rad + l, l = avgdeg for girth >= 5): holds on paper for every triangle-free, C4-free graph of
radius 2 with l <= 6 (and radius 1 is a star). This covers the rad-2 family members t_6_5 (avgdeg 4.92) and t_8_6 (avgdeg 5.68). (Corrected 02:44 CET; an earlier version named the wrong files.)
