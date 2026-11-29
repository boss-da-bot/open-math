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
