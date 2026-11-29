# RG+(7) for roots of eccentricity <= 2 (paper proof, 2026-11-29 02:45 CET)

Status: paper proof, not in Lean. Written overnight; re-read once, needs an independent check.

## Statement (E2-RG+(7))
Let (R, r) be a connected rooted graph of girth >= 5 with ecc(r) <= 2 and every non-root vertex of degree >= 2.
If every induced path starting at r has at most 7 vertices (L(r) <= 7), then 2m <= 6(n - 1).

Notation: N1 = N(r), N2 = vertices at distance 2, H = R[N2], s(a) = deg_H(a) for a in N2, pi(a) = the parent
of a (its unique neighbour in N1; two parents would give a C4 through r), C(p) = children of p, S(a) = N_H(a).
Girth 5 gives: N1 is independent, each C(p) is independent, a vertex of N2 has at most one H-neighbour in each
C(p), and two vertices with a common neighbour are never adjacent (no triangle) nor share a second one (no C4).
Edge count: 2m = 2|N1| + 2|N2| + sum_{N2} s, so the claim is  sum_{N2} s <= 4(|N1| + |N2|).
We prove the stronger  sum_{N2} s <= 4|N2|.

## End rule
If p_1 = r, ..., p_k is an induced path and no neighbour of p_k extends it, then every neighbour y of p_k other
than p_{k-1} is adjacent to some p_i with i <= k - 3, and distinct y use distinct p_i (else a C4).
With L(r) <= 7 this applies to every induced path from r with 7 vertices: its last vertex has degree <= 5.

## Step 1: minimal counterexample has s >= 3 on N2
Take a counterexample with n minimal. Peel repeatedly: delete an N2 vertex of current degree <= 3, or an N1
vertex all of whose children are already deleted (current degree 1). Let X be the deleted set. Each deletion
removes <= 3 edges, so e_inc(X) <= 3|X|. Remaining N2 vertices keep their parent (a parent is deleted only after
all its children), so R - X is connected, has ecc(r) <= 2, girth >= 5, non-root degrees >= 4 >= 2 for N2 and >= 2
for N1 (r plus a surviving child), and L(r) <= 7 (induced paths of a subgraph are induced in R). If X is not empty,
minimality gives 2(m - e_inc) <= 6(n - |X| - 1), hence 2m <= 6(n - 1), contradiction. So nothing peels:
every N2 vertex has degree >= 4, i.e. s >= 3.

## Step 2: s <= 5 on N2
Let w in N2 with s(w) >= 5, P = pi(w), S(w) = {u_1, ..., u_s}, q_i = pi(u_i). The q_i are distinct and differ from
P (C4 through the common parent). deg(w) >= 6, so w is never the 7th vertex of an induced path from r.

Fix i, v in S(u_i) - {w}, b in S(v) - {u_i} (they exist since s >= 3). Note v, b are not in S(w) (triangle, C4).

(F1) For a in S(b) - {v}, the path r pi(a) a b v u_i w has 7 vertices and ends at w, so it is not induced.
Its only possible chords are pi(a) = q_i, pi(a) = P, a ~ w (all others create a triangle or C4). Hence
   a in C(q_i) or a in C(P) or a in S(w).
(F2) For j != i call j blocked if v in C(q_j), or b in C(q_j), or b ~ u_j; at most 3 indices are blocked
(b has at most one neighbour in S(w), C4). For unblocked j the path r q_j u_j w u_i v b is induced (check: every
other chord gives a triangle or C4), has 7 vertices, so by the end rule each a in S(b) - {v} is adjacent to
q_j, u_j or w (pi(b) uses r), at most one each.
Combine for an unblocked j: a in C(P) - S(w) is impossible (a ~ u_j gives the C4 a P w u_j; a is not in C(q_j));
a in C(q_i) - S(w) must be adjacent to u_j; a in S(w) is fine. So S(b) - {v} contains at most one vertex of
S(w) and at most one vertex a* of C(q_i), the latter adjacent to u_j. Thus s(b) <= 3, so s(b) = 3, and a* exists
and is adjacent to u_j, for EVERY unblocked j. Two unblocked j, j' give the C4 a* u_j w u_j'.
If s(w) >= 6 there are >= s - 1 - 3 >= 2 unblocked j: contradiction. So s <= 5 everywhere.

## Step 3: structure around s = 5
Let s(w) = 5. Then at least one j is unblocked for every choice of (i, v, b), so:
(a) every b as above (b in S(v) - {u_i}, v in S(u_i) - {w}) has s(b) = 3 and is adjacent to some u_k, k != i;
(b) every v in V2(w) := union of S(u_i) - {w} has s(v) = 3: pick b in S(v) - {u_i}; by (a) b ~ u_k, and then v is
    a "b" for the triple (k, b, v) (v in S(b) - {u_k}, v not u_k), so s(v) = 3 by (a).
(c) if v in V2(w) through x = u_i, then every vertex of S(v) - {x} has s = 3 (they are "b" vertices for (i, v)).
The sets S(u_i) - {w} are pairwise disjoint (C4) and each has >= 2 vertices, so |V2(w)| >= 10.

## Step 4: discharging
Each w with s(w) = 5 sends 1/|V2(w)| <= 1/10 to every vertex of V2(w). Receivers have s = 3 (by (b)), so no
vertex both sends and receives. A receiver v gets each donor w' through a unique x in S(v) cap S(w') (C4).
Let Xv = set of x in S(v) used by some donor. If |Xv| >= 2, (c) applied to two of them shows every vertex of S(v)
has s = 3, so each x has <= 2 donors (its other neighbours), total <= 6. If |Xv| = 1, the donors are among the
<= 4 other neighbours of x. Either way v receives <= 6/10.
Final charges: s = 5 -> 4, s = 4 -> 4, s = 3 -> at most 3.6. Hence sum_{N2} s <= 4|N2|, contradicting the
counterexample. QED.

## Consequence for G5 and WOWII 133
Centre shortcut (small_cases.md): if G is connected, girth >= 5, min degree >= 2, D = ceil(avgdeg), and some
vertex c with ecc(c) <= 2 has deg(c) >= D, then E2-RG+(D) at root c gives L(c) >= D + 1 (else avgdeg < D - 1),
and the end rule at c (deg(c) - 1 >= D - 1 neighbours besides p_2, at most D - 2 blocked) extends the path to
D + 2 >= avgdeg + 2 vertices. With RG+(<= 6) and E2-RG+(7) this gives G5 for such graphs with avgdeg <= 7.
For triangle-free C4-free radius-2 graphs l = avgdeg, so 133 (path >= rad + l) follows.
Rad-2 family (search/rad2, checked by script: rad 2, girth 5, min degree >= 3, centre 0 has degree D >= ceil(avgdeg)):
  t_6_5 (4.92), t_8_6 (5.68): covered by RG+(6);  t_10_8 (6.90): NEW, covered by E2-RG+(7);
  t_8_12 (7.12), t_15_6 (7.34), t_20_5 (7.59): need E2-RG+(8);  t_12_10 (8.11): needs E2-RG+(9).
  [Update 03:12 CET: E2-RG+(8) is now proven (e2_rgplus8_proof.md) and t_12_10 follows from it with
  double_extension.md; see search/rad2/coverage_table.md.]
