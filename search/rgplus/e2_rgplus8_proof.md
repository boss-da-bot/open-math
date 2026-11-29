# RG+(8) for roots of eccentricity <= 2 (paper proof, 2026-11-29 03:05 CET)

Status: paper proof, not in Lean. Re-checked once chord by chord; needs an independent check.
Builds on e2_rgplus8_partial.md (same notation) and closes its open s = 6 case.

## Statement (E2-RG+(8))
(R, r) connected, girth >= 5, ecc(r) <= 2, non-root degrees >= 2, L(r) <= 8  =>  2m <= 7(n - 1).
Notation: N1, N2, H = R[N2], s = deg_H, pi = parent, C(p) = children, S = H-neighbourhood.
2m = 2|N1| + 2|N2| + sum s, so the claim is sum_{N2} s <= 5(|N1| + |N2|). We prove sum_{N2} s <= 5|N2|.
End rule: the 8th vertex of an induced path from r has its other neighbours touching distinct vertices among
positions 1..5 (adjacency to position 6 or 7 closes a triangle or C4).

## Minimal counterexample
(M1) s >= 3 on N2 (peel N2 vertices of current degree <= 3 and childless N1 vertices: e_inc <= 3|X| <= 3.5|X|;
     surviving N2 vertices keep their parent, so the rest stays in the class).
(M2) No edge between two vertices with s = 3: X = {b, c}, e_inc = 7 <= 7 (a parent left childless joins X at cost 1;
     other vertices lose <= 1 neighbour and keep >= 3).
low = (s <= 4), high = (s >= 6).

## Chains and Lemma C
w high, P = pi(w), S(w) = {u_1..u_s}, q_i = pi(u_i) (distinct, != P). V2(w) = union of S(u_i) - {w}; each vertex of
V2(w) has exactly one neighbour in S(w) (two give a C4). A chain (i, v, b, c) is an induced H-path w u_i v b c with
c not adjacent to w.
(F1) For a in S(c) - {b}, r pi(a) a c b v u_i w would put w (degree >= 7) at position 8, so it has a chord:
     pi(a) in {pi(v), q_i, P}, or a in S(u_i), or a in S(w).
(F2) j != i is blocked if pi(v), pi(b) or pi(c) is q_j, or u_j ~ b, or u_j ~ c. For unblocked j the path
     r q_j u_j w u_i v b c is induced, so (end rule) each a in S(c) - {b} is in C(q_j), S(u_j), S(w) or S(u_i).
Lemma C. Let U = number of unblocked j (U >= s - 6). If U >= 1 then every a in S(c) - {b} lies in S(w), in S(u_i),
or in (C(pi(v)) + C(q_i)) and is adjacent to u_j for every unblocked j (a in C(P) adjacent to u_j is a C4
P a u_j w). At most one vertex of each kind (C4 at w, at u_i, at u_j), so s(c) <= 4.
If U >= 2 the third kind is empty (C4 a u_j w u_j'), so s(c) = 3 and c is adjacent to some u_k and to some
x in S(u_i) - {v}. If U = 1, all five blocking conditions hold with distinct indices; in particular c ~ some u_k.

## Step 1: s <= 7
If s(w) >= 8 every chain has U >= 2. For a chain (i, v, b, c) (exists: s >= 3 everywhere, and b has >= 2
candidates for c, at most one adjacent to w) we get s(c) = 3 and c ~ x in S(u_i) - {v}; (i, x, c, b) is again a
chain (every chord closes a triangle or C4), so s(b) = 3, and b ~ c contradicts (M2).

## Step 2: s(w) = 7 => every vertex of V2(w) is low
Every chain has U >= 1, so its c is adjacent to some u_k (Lemma C); k != i (C4 u_i v b c), u_k is not adjacent to b
(triangle), so (k, c, b, v) is a chain ending at v and Lemma C gives s(v) <= 4. Every v in V2(w) is the end of such
a chain. |V2(w)| >= 7 * 2 = 14.

## Step 3: s(w) = 6 => every vertex of V2(w) has s <= 5, and s = 5 is rigid
Let v in V2(w), v ~ u_i, s(v) >= 5. Every chain ending at v has U = 0 (else s(v) <= 4).
(a) Every b in S(v) - {u_i} has a neighbour in S(w). If not: a c in S(b) - {v} in V2(w), via u_k, would give the
    chain (k, c, b, v) with at most 4 blocking conditions (pi(c), pi(b), pi(v), and u_i ~ v), so U >= 1; hence no
    such c, and c is not in S(w) either. Then the chain (i, v, b, c) has at most 3 blocking conditions, U >= 2,
    and Lemma C puts c in V2(w): contradiction.
(b) The S(w)-neighbours of the b's are distinct (C4 at v), not u_i (triangle).
(c) pi(v) = q_j1 for some j1 != i: pick b_t (~ u_t) and y in S(b_t) - {v, u_t}. If y in V2(w), (k, y, b_t, v) is a
    chain ending at v with U = 0, which needs pi(v) to block an index. If not, (i, v, b_t, y) has at most 4
    blocking conditions; U >= 2 would put y in V2(w), so U = 1 and all four conditions hold, including pi(v) = q_j1.
    Then no b is adjacent to u_j1 (C4 q_j1 v b u_j1), so s(v) - 1 <= |[6] - {i, j1}| = 4.
So s(v) <= 5, and if s(v) = 5 then all four H-neighbours of v other than u_i lie in V2(w) ("v in A").
(d) A vertex b in A has at most 2 neighbours in A. Write iota(x) for the index of the S(w)-neighbour of x and
    rho(x) for the index with pi(x) = q_rho(x) (defined on A by (c)). If v, c in A are neighbours of b, then
    (iota(v), v, b, c) is a chain (iota(c) != iota(v), else a C4) whose end c has s = 5, so U = 0:
    {iota(v), rho(v), rho(b), rho(c), iota(b), iota(c)} = [6]. So {iota(v), rho(v), iota(c), rho(c)} = F :=
    [6] - {iota(b), rho(b)}. Three A-neighbours v1, v2, v3 with iota values a1, a2, a3 in F = {a1, a2, a3, a4}:
    the pairs force {rho(v1), rho(v2)} = {a3, a4}, {rho(v1), rho(v3)} = {a2, a4}, {rho(v2), rho(v3)} = {a1, a4};
    the first two give rho(v1) = a4, then rho(v2) = a3, rho(v3) = a2, against the third. Contradiction.
(e) Counting. Let Lambda = V2(w) - A (all low). Each b in A has >= 2 of its 4 V2-neighbours in Lambda, and each
    x in Lambda has <= s(x) - 1 <= 3 neighbours in V2(w), so 2|A| <= 3|Lambda| and
    |V2(w)| = |A| + |Lambda| <= 2.5|Lambda|. Since |V2(w)| >= 12, |Lambda| >= 5.

## Step 4: discharging
No vertex of V2(h) is high when h is high (Steps 2, 3), so two high vertices never have a common neighbour.
Each high h sends (s(h) - 5)/|Lambda(h)| to every low vertex of V2(h) (Lambda(h) = V2(h) when s(h) = 7):
at most 2/14 or 1/5. A low vertex x receives only from high h with a common neighbour y in S(x) (unique, C4),
and each y has at most one high neighbour, so x receives from <= s(x) <= 4 donors, in total <= 4/5 < 1 <= 5 - s(x).
After the moves every vertex has charge <= 5, so sum_{N2} s <= 5|N2|. Contradiction. QED.

## Consequence
With the centre shortcut: G5, hence WOWII 133, for girth-5 graphs with min degree >= 2 that have a vertex c with
ecc(c) <= 2 and deg(c) >= ceil(avgdeg) <= 8. Rad-2 family: t_8_12 (avgdeg 7.12, centre degree 8) is now covered,
and t_15_6, t_20_5 also follow from this without the size condition of class_deletion.md.
t_12_10 (avgdeg 8.11) follows from E2-RG+(8) plus the double extension (double_extension.md).
