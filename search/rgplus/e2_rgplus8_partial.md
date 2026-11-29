# E2-RG+(8): partial results (paper, started 2026-11-29 02:50 CET)

Setting as in e2_rgplus7_proof.md, now with L(r) <= 8 and target sum_{N2} s <= 5(|N1| + |N2|) (we aim at <= 5|N2|).
End rule: the last vertex of an induced 8-vertex path from r has degree <= 6 and its other neighbours touch
distinct path vertices among positions 1..5.

## Minimal counterexample (MC)
(M1) s >= 3 on N2 (peel N2 vertices of current degree <= 3 and childless N1 vertices; e_inc <= 3|X| <= 3.5|X|).
(M2) no edge between two vertices with s = 3 (X = the edge: e_inc = 7 <= 7; outside vertices lose <= 1 neighbour
     by girth; a parent left without children is added at cost 1).
(M3) a vertex with s = 4 has at most 2 neighbours with s = 3 (X = star with 3 leaves: e_inc = 14 <= 14).
"low" means s <= 4, "high" means s >= 6.

## Chains
Fix w with s(w) = s >= 6, P = pi(w), S(w) = {u_1..u_s}, q_i = pi(u_i) (distinct, != P).
A chain (i, v, b, c) is an induced H-path w u_i v b c with c not adjacent to w.
(F1) For a in S(c) - {b}: the path r pi(a) a c b v u_i w would end at w (degree >= 7) at position 8, so it has a
     chord: a in C(pi(v)) or C(q_i) or C(P) or S(u_i) or S(w).
(F2) Index j != i is blocked if pi(v), pi(b) or pi(c) = q_j, or u_j ~ b, or u_j ~ c (<= 5 blocked indices).
     For unblocked j, r q_j u_j w u_i v b c is induced with 8 vertices, so each a in S(c) - {b} touches q_j, u_j,
     w or u_i. Combining with (F1): a is in S(w), or in S(u_i), or a is in C(pi(v)) or C(q_i) and adjacent to u_j.
Lemma C. Let U = number of unblocked j (U >= s - 6).
  U >= 1: s(c) <= 4, and S(c) - {b} has at most one vertex of S(w), one of S(u_i), and one more (adjacent to u_j).
  U >= 2: s(c) = 3 and c is adjacent to some u_k and to some x in S(u_i) - {v}.
  U = 1: all five blocks use distinct indices, in particular c ~ some u_k.

## Results
(R1) s <= 7. If s(w) >= 8, every chain has U >= 2. Take a chain (i, v, b, c): s(c) = 3, c ~ x in S(u_i) - {v}.
     Then (i, x, c, b) is a chain (checked: induced, b not adjacent to w), so s(b) = 3. b ~ c contradicts (M2).
(R2) If s(w) = 7, every v in V2(w) = union of S(u_i) - {w} has s(v) <= 4. Every chain has U >= 1, so c ~ u_k
     (Lemma C), u_k is not adjacent to b (triangle), and (k, c, b, v) is a chain ending at v, so s(v) <= 4.
     |V2(w)| >= 14.
(R3) (conditional) If every high w has all of V2(w) low, then every vertex x has at most one high neighbour
     (two high neighbours w', w'' of x: w'' is in V2(w')), and the discharging "w sends (s(w) - 5)/|V2(w)| to
     each vertex of V2(w)" gives each receiver at most s(v)/7 <= 4/7 < its deficit, so sum s <= 5|N2|.
OPEN: s(w) = 6, where chains with U = 0 (all five blocks used, v, b, c all in V2(w)) give no bound on s(c).

## s(w) = 6 (02:53 CET)
(R4) If s(w) = 6, every v in V2(w) has s(v) <= 5, and s(v) = 5 forces a rigid shape (R5):
     pi(v) = q_j1 for some j1 != i, and the 4 vertices of S(v) - {u_i} are in V2(w), adjacent to u_t for
     t in [6] - {i, j1} (one each).
  Proof sketch. Let s(v) >= 5. A chain ending at v with U >= 1 would give s(v) <= 4, so every chain ending at v
  has U = 0. (a) Every b in S(v) - {u_i} is in V2(w): otherwise every c in S(b) - {v} is outside V2(w) (else
  (k, c, b, v) is a chain ending at v with at most 4 blocks), so chain (i, v, b, c) has U = 1 exactly, s(c) = 3,
  c ~ x in S(u_i) - {v}, and then chain (i, x, c, b) has at most 3 blocks, so U >= 2 and Lemma C puts b in V2(w).
  (b) The u-neighbours of the b's are distinct (C4 at v), differ from u_i (triangle) and from u_j1 when
  pi(v) = q_j1 (C4). (c) pi(v) is some q_j1: take b_t and y in S(b_t) - {v, u_t}; if y is in V2(w) the chain
  (k, y, b_t, v) has U = 0, which needs pi(v) to block an index; if not, chain (i, v, b_t, y) has U = 1, again
  with pi(v) blocking an index. Hence s(v) - 1 <= 4.
  Further: for v with s(v) = 5 and its neighbour b_t, either every c in S(b_t) - {v, u_t} is in V2(w) (with an
  index-perfect U = 0 pattern), or s(b_t) <= 4 and some c there has s(c) = 3.
OPEN: the "perfect" case, where V2(w) has only s = 5 vertices with all neighbours inside V2(w) and S(w)
(locally like the Hoffman-Singleton graph rooted at a vertex). Hoffman-Singleton itself has L(r) = 14 or more,
so L(r) <= 8 must kill it through longer paths, e.g. r q_j1 v b_t u_t w u_k y (8 vertices, end y): each of
the 4 other neighbours of y touches exactly one of q_j1, v, b_t, u_t. A counting argument over the many valid
(v, t) looks plausible but is not done.

## Ball lemma (03:00 CET)
For any w in N2 with parent P, B(w) = {w} + S(w) + V2(w) contains no sibling of w (a sibling at distance <= 2
gives a triangle or C4), so every induced path of H[B(w)] from w extends through r P: L_B(w) <= l - 2, and
E2-RG+(l - 2) gives 2e(B(w)) <= (l - 3)(|B(w)| - 1), i.e. 2e(H[V2(w)]) <= (l - 5)(s(w) + |V2(w)|).
For l = 8 and s(w) = 6 this bounds the R5 vertices of V2(w): |A| <= 18 + sum over low v in V2(w) of (3 - deg in V2),
and with Lambda = low part of V2(w) the deficit (5 - s) summed over S(w) and Lambda is >= max(|Lambda|, 6 - E),
E = number of edges from Lambda to outside B(w). This gives deficit >= 2 near every s = 6 vertex but the simple
receiving count needs about 5, so the s = 6 case is still OPEN.
