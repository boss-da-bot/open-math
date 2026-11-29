# E2-RG+(9): minimal-counterexample structure (paper, started 2026-11-29 03:30 CET, written 03:43 CET)

Status: paper, partial. Not in Lean. Large-s case closed (s <= 9); s = 7, 8 open.

## Strong form E2S(l) and reducible sets (any l, k = l - 3)
E2S(l): (R, r) rooted, girth >= 5, ecc(r) <= 2, L(r) <= l  =>  X = sum_{N2} s <= k |N2|.
E2S(l) implies E2-RG+(l) (2m = 2|N1| + 2|N2| + X). No degree condition is needed, and deleting N2 vertices
keeps ecc(r) <= 2 and L(r) <= l. Take a counterexample with |N2| minimal (MC).
(Red) A nonempty Y in N2 cannot satisfy 2(sum_Y s - e(Y)) <= k|Y| (else delete Y and use minimality).
  l = 9 (k = 6): (M1) s >= 4 (Y = one vertex with s <= 3);
                 (M2) the vertices with s = 4 induce a forest (Y = a cycle of them: 2(4|Y| - |Y|) = 6|Y|).
Sanity: rooted Petersen graph is tight for E2S(5) (L = 5, X = 12 = 2 * 6), checked with search/e2s/e2sub.c.

## Lemma C_l (any l >= 7, t = l - 5)
w in N2 with s(w) = sigma >= l - 2, P = pi(w), S(w) = {u_1..u_sigma}, q_j = pi(u_j). A chain (i; x_1..x_t) is an
induced H-path w u_i x_1 .. x_t. Write x_-1 = w, x_0 = u_i. Index j != i is blocked if pi(x_m) = q_j for some
m in 1..t, or u_j ~ x_m for some m in 2..t (u_j ~ x_1 is a C4). U = number of unblocked j >= sigma - 2t.
Claim. If U >= 2, then S(x_t) - x_{t-1} lies in S(x_-1) u S(x_0) u ... u S(x_{t-3}), at most one vertex in each,
so s(x_t) <= t. If U = 1 (unblocked j), at most one further vertex, and it lies in S(u_j).
Proof. (F2) For unblocked j, A_j = r q_j u_j w u_i x_1 .. x_t is induced (q_j != P, q_j != q_i, the u's are
pairwise non-adjacent, and the only possible chords are the blocking conditions). It has l vertices, so by the
end rule every a in S(x_t) - x_{t-1} touches one of q_j, u_j, x_-1, .., x_{t-3}, distinct a's distinct vertices
(C4), and pi(x_t) uses r.
(F1) B_a = r pi(a) a x_t .. x_1 u_i w has l vertices and ends at w with deg(w) - 1 = sigma >= l - 2 > l - 3, so it
is not induced. Its possible chords: a ~ x_m (m <= t - 3; t - 1 is a triangle, t - 2 a C4), a ~ u_i, a ~ w, or
pi(a) in {pi(x_1), .., pi(x_{t-2}), q_i, P} (pi(x_{t-1}), pi(x_t) give a C4 or a triangle).
If a misses S(x_-1) .. S(x_{t-3}), then pi(a) is in that set and by (F2) a touches q_j or u_j. a in C(q_j) would
make j blocked (q_j is not q_i or P), so a ~ u_j, and pi(a) != P (C4 a P w u_j). Two unblocked j, j' would give
the C4 a u_j w u_j'. QED.
Existence: from any w u_i x_1, a chain exists if s(x_{m-1}) >= m for m = 2..t (each of w, u_i, x_1..x_{m-4} blocks
at most one neighbour of x_{m-1}, and x_{m-3} none). In the l = 9 MC (s >= 4 = t) chains start at every
x_1 in V2(w). From l = 10 on, MC only gives s >= floor(k/2) + 1 < t, so the method as is stops at l = 9.
Consistency: l = 7 (t = 2) gives s(x_2) <= 2 < 3 (E2-RG+(7) Step 2), l = 8 (t = 3) gives Lemma C of
e2_rgplus8_proof.md.

## l = 9, Step 1: s <= 9 in the MC
Let sigma = s(w) >= 10, so every chain has U >= sigma - 8 >= 2. Take a chain (i; v, b, c, d) (exists by (M1)).
s(d) <= 4 = min, so S(d) = {c, u_k, y, z} with u_k in S(w) (k != i), y in S(u_i) - v, z in S(v) - b.
The following are chains (each pair checked: every chord closes a triangle, a C4, or contradicts an earlier
non-adjacency), so their ends have s = 4 with the same forced shape:
  (k; d, c, b, v) -> s(v) = 4;  (i; v, z, d, c) -> s(c) = 4;  (k; d, z, v, b) -> s(b) = 4, and b ~ some u_m;
  (m; b, c, d, z) -> s(z) = 4.
Then v b c d z is a 5-cycle of s = 4 vertices, contradicting (M2). So s <= 9.

## l = 9, Step 2: s(w) = 9 => every vertex of V2(w) has s <= 5
Now U >= 1 for every chain. For a chain (i; v, b, c, d): if U >= 2, d ~ some u_k (Step 1 shape); if U = 1 the
seven blocking conditions hit the seven blocked indices one each, so all hold, including u_j ~ d. So d ~ u_k,
and (k; d, c, b, v) is a chain with U >= 1, giving s(v) <= t + 1 = 5. Every v in V2(w) starts a chain.
Also: two vertices with s = 9 never share a neighbour (one would be in V2 of the other).
|V2(w)| = sum_i (s(u_i) - 1) >= 27.

## Computer check of Lemma C_l (03:46 CET)
search/e2s/lemmaC.py on states of the local search e2s.c (root degree 11, 4 children per parent, two hub vertices
kept at high s; every state has L(r) <= l). All chains from vertices with s >= l - 2, both claims (U >= 2 and
U = 1): l = 7: 13,349 chains, l = 8: 51,990, l = 9: 24,722; no violation (lemmaC_summary.md).
Control: the same check on states with only L(r) <= 12 fails in about half the chains, so the test has teeth.
The states are sparse (average s about 2.3), so this tests the chord bookkeeping, not the dense regime.

## l = 9, s(w) = 8 (partial)
Notation: iota(x) = index of the S(w)-neighbour of x, rho(x) = index with pi(x) = q_rho(x) (when defined).
Let v in V2(w), v ~ u_i, s(v) >= 6. Every chain ending at v has U = 0 (else s(v) <= 5).
(a) Every b in S(v) - u_i has iota(b) defined. Else pick c in S(b) - v and d in S(c) - b outside S(w) and S(u_i)
    (possible: s(c) >= 4, at most one neighbour of c in each). The chain (i; v, b, c, d) has at most 6 blocking
    conditions for 7 indices, so U >= 1, and in both cases (U >= 2: forced shape; U = 1: all six conditions hold)
    d ~ u_k with k != i. Then (k; d, c, b, v) is a chain ending at v whose conditions miss iota(b): U >= 1,
    contradiction.
(b) The iota(b) are distinct (C4 at v), differ from i (triangle) and from rho(v) (C4 q v b u).
(c) rho(v) is defined: take b, c in S(b) - {v, u_iota(b)}, d as in (a). If iota(d) = k is defined, (k; d, c, b, v) is a
    chain ending at v, U = 0 forces rho(v). If not, (i; v, b, c, d) misses the condition on d, so U >= 1; U >= 2 is
    impossible (it forces d ~ u_k), so U = 1 and all six other conditions hold, rho(v) among them.
So s(v) - 1 <= |[8] - {i, rho(v)}| = 6: every vertex of V2(w) has s <= 7, and s >= 6 forces the rigid shape
(all non-u_i neighbours attached to distinct u's, parent among the q's).
(d) (03:47 CET) Every c in S(b) - {v, u_iota(b)} (b in S(v) - u_i, s(v) >= 6) has iota(c) defined (both cases of (c)
    list iota(c) among the conditions that hold), so c is in V2(w). Moreover s(c) <= 5:
    S(c) = {b} + {u_iota(c)} + (at most one vertex of S(u_i)) + D, D = the rest. For d in D the chain
    (i; v, b, c, d) is valid. If iota(d) were undefined, that chain has <= 6 conditions, U >= 1; U >= 2 forces
    d ~ some u (contradiction), so U = 1 and Lemma C_9 gives S(d) - c inside S(u_i) + S(v) + {a*}, so s(d) = 4 and
    d ~ z in S(v) - b, z != u_i, i.e. z = b' in S(v) - u_i; but then d is a "c" for b' and has iota(d) defined by
    the first sentence: contradiction. So iota(d) = k is defined and (k; d, c, b, v) is a chain ending at v, U = 0:
    {rho(d), k} is the 2-set [8] - {rho(c), rho(b), rho(v), iota(c), iota(b), i}. Different d in D have different
    k (C4 at c), so |D| <= 2 and s(c) <= 1 + 1 + 1 + 2 = 5.
(e) Low count. If some v in V2(w) has s(v) >= 6, its >= 5 neighbours b != u_i each have >= 2 such c (s(b) >= 4),
    all distinct (C4 at v), all in V2(w), all low. Otherwise all of V2(w) is low. So |Lambda(w)| >= 10, where
    Lambda(w) = low vertices of V2(w); w can send (8 - 6)/10 = 1/5 to each.
Still needed for s(w) = 8: nothing more for the donor side; V2(w) may contain s = 7 vertices (rigid shape), which
matters on the receiving side (two high vertices sharing a neighbour). For s(w) = 7 already (a) fails: 7
blocking conditions on 6 indices leave U = 0 possible everywhere.

## Discharging plan for l = 9 (status)
Each high w sends (s(w) - 6)/|Lambda(w)| to each low vertex of V2(w): s = 9: 3/27 = 1/9 (Step 2, all of V2 low);
s = 8: <= 1/5 (above); s = 7: needs |Lambda(w)| >= 5 (OPEN). A low x (deficit 6 - s(x) >= 1) receives through
each neighbour y from the high neighbours of y. If no y has two high neighbours, x gets <= 5 * 1/5 = 1: done.
Two high vertices with a common neighbour must both have s in {7, 8} with not both 8 (Step 2 and (c): V2 of an
s = 8 vertex has s <= 7). So the remaining work is all at s = 7: a low-vertex count in V2(w), and a bound for
receivers next to two high vertices of types (7, 7) or (8, 7).

## Where l = 9 stands (03:50 CET)
Without vertices of s = 7 the proof closes: high vertices have s in {8, 9}; two of them never share a neighbour
(V2 of an s = 9 vertex is low, V2 of an s = 8 vertex has s <= 7), so a low vertex receives <= 1/5 through each of
its <= 5 neighbours, total <= 1 <= 6 - s. All the remaining difficulty is s(w) = 7:
 - donor side: need >= 5 low vertices in V2(w);
 - receiver side: a low vertex next to two high vertices of types (7, 7) or (8, 7).
Why s = 7 is harder than the s = 6 case of l = 8: a chain from w has 7 blocking conditions and only 6 other
indices, so U = 0 never needs all conditions to hold (U >= sigma - 8 = -1; at l = 8, s = 6 had U >= 0 with five
conditions on five indices, which is what made the index counting there rigid). The (a)-(c) arguments above all
use "U = 1 means every condition holds", which is gone at s = 7.
Unconditional consequence of this file: none yet beyond structure (E2-RG+(9) still open).

## Open for l = 9
s(w) in {7, 8}: chains with U = 0 (all seven conditions used) give no bound on the end, the same difficulty as
s = 6 at l = 8, but now two values. If both were shown to make V2(w) low with no shared neighbours between high
vertices, the l = 8 discharging (w sends (s(w) - 6)/|V2(w)|, a low vertex receives from <= 5 donors) closes it.

## Weak form with sigma = 7 passing to parents (04:50 CET)
Target (weak form, E2-RG+(9)): X <= 6|N2| + 6a. The weak MC still has (M1) s >= 4 and (M2) (deleting an N2 vertex
with s <= 3 or a cycle of s = 4 vertices removes <= 4 edges per vertex = (l - 1)/2), so every structural lemma above
holds in it. Discharge only the sigma in {8, 9} donors to low vertices as above (safe: two such donors never share a
neighbour, a low vertex gets <= 1/5 per neighbour). Afterwards sum_{N2}(s - 6) <= #{s = 7} - (leftover deficits),
where an s = 4 vertex keeps a deficit >= 2 - 4/5 = 6/5. Passing 1 from each s = 7 vertex to its parent (budget 6)
needs #{s = 7} <= 6a + (leftover deficits). This does not follow from anything proven: nothing bounds |N2| in terms
of a, and many s = 7 siblings do not create long paths (siblings only block paths through their parent). So the s = 7
vertices must still be paid mostly by low vertices, which is exactly the open donor/receiver count for sigma = 7.
Verdict: this variant does not avoid the sigma = 7 analysis.
