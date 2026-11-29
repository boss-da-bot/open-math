# Toward a general radius-2 theorem (2026-11-29 03:22 CET)

Question: does the double-extension argument give G5 for all radius-2 girth-5 graphs, or a clear class?
Short answer: it gives a general conditional theorem for every l (Lean-checked), and the unconditional part
is exactly Theorem R2 (avgdeg <= 9 with centre conditions). The missing input is E2-RG+(l) for l >= 9, and
none of the reductions found so far supplies it without full RG+ at a lower level.

## 1. General conditional theorem (any l; Lean: lean/OpenMath/DoubleExt.lean, radius2_B, radius2_C)
G triangle-free and C4-free (girth >= 5), c a vertex, l >= 2. Assume E2-RG+(l) holds at c (RGAt G l c in Lean:
if all induced paths from c have <= l vertices then 2m <= (l-1)(n-1)) and 2m > (l-1)(n-1).
 (B) deg(c) >= l and 2m <= l n  ==>  induced path on l + 2 >= avgdeg + 2 vertices.
 (C) deg(c) >= l, all neighbours of c of degree >= l + 1, 2m <= (l+1) n  ==>  induced path on l + 3 >= avgdeg + 2.
So "E2-RG+(l) for all l" would give G5 (and WOWII 133 for triangle-free C4-free graphs) for every radius-2
graph with a centre meeting (B) or (C) at l = ceil(avgdeg) (resp. ceil(avgdeg) - 1).
Proven inputs: E2-RG+(l) for l <= 8 (paper). Hence the unconditional Theorem R2 (radius2_theorem.md).

## 2. Why two extensions is the natural stop
k-fold extension at c (same counting as the double extension): a path of L0 vertices starting at c extends k
times if deg(c) >= L0 - 1 and every vertex at distance 1 .. k-1 from c has degree >= L0 + k - 2. At a centre of
a radius-2 graph, k = 3 asks this of every vertex of G, and then the plain greedy bound already wins:
Lean min_degree_path: C3/C4-free with minimum degree >= k >= 2 gives an induced path on k + 2 vertices (endpoint
x of a path on L vertices extends when deg(x) >= L - 1). So G5 holds whenever min degree >= avgdeg.
Extensions therefore cannot replace E2-RG+(l) for growing l: each extension needs degree about l at the new
vertices, and a third one needs it everywhere.

## 3. Reductions of E2-RG+(l) to rooted bounds one or two levels lower (paper)
Notation as in class_deletion.md: a = |N1|, b = |N2|, H = R[N2], X = 2e(H), c_P = |C(P)|, k = l - 3.
Goal X <= k(a + b).
 (i) Class deletion (class_deletion.md): with RG+(l - 2) and H connected, X <= k b (a-1)/(a-2); enough when
     b <= a(a - 2).
 (ii) Parent-rooted bound (new, rp_check.py): for P in N1 let R_P = G[{P} u N2]. An induced path from P in R_P
     never meets N1 - P, so r + path is induced: L_{R_P}(P) <= l - 1. If H is connected, R_P is connected, and
     RG+(l - 1) on (R_P, P) (non-root leaves peel off since l - 2 >= 2) gives
        2 c_P + X <= (l - 2) b,  i.e.  X <= (l - 2) b - 2 max_P c_P <= (l - 2) b - 2b/a.
     This is <= k(a + b) when b(a - 2) <= k a^2, i.e. b <= (l - 3) a^2/(a - 2) (about (l - 3)(a + 2)).
     Numerically checked for L(r) <= 7 (so that RG+(L - 1) is the proven RG+(<= 6)): 1105 random rooted graphs,
     no failure.
 Both need RG+ (any root) one or two levels down. The substructures (H[K + y] rooted at y, R_P rooted at P) have
 no eccentricity bound, so E2-RG+ does not feed itself: an induction purely inside eccentricity 2 is not
 available from these lemmas. Coverage they give: (i) l <= 8, (ii) l <= 7, both already known.
 Note on slack: embedding an arbitrary rooted graph (R', y) as the N2 layer with singleton classes turns
 E2-RG+(l) into 2e(R') <= 2(l - 3)|R'|, twice the RG+(l - 2) bound, so E2-RG+ is not literally equivalent to
 RG+ at a lower level; the hard instances have large classes.

## 4. What would finish radius 2
 - E2-RG+(l) for all l by a direct argument (minimal counterexample; the l = 7, 8 proofs
   use reducibility of adjacent low vertices, which fails from l = 9 on: two adjacent s = 4 vertices carry 9 > 8
   edges); or
 - full RG+(l) for all l (then (i) or (ii) gives E2-RG+ under the size conditions, and RG+ at a max-degree root
   gives G5 directly for all graphs, not only radius 2).

## 5. Beyond radius 2: the same argument at a dense 2-ball, and at any vertex for l <= 6 (03:24 CET)
The radius-2 hypothesis is only used to apply E2-RG+(l) at c. Two ways to drop it (paper, short):
 (a) Any radius, l <= 6. RG+(6) holds for every root (rgplus6_proof.md). So for any connected girth-5 graph G
     with 6 < avgdeg <= 7 and a vertex c with deg(c) >= 6 whose neighbours all have degree >= 7: 2m > 5(n - 1),
     so L(c) >= 7, and the double extension gives an induced path on 9 >= avgdeg + 2 vertices. So G5 holds for
     this class whatever the radius. WOWII 133 (path >= rad + avgdeg for triangle-free C4-free G) follows from
     this only when rad <= 2. (avgdeg <= 6 is case (A).)
 (b) Dense 2-ball, l <= 8. Let B = G[ball of radius 2 around c]. B is connected, girth >= 5, ecc_B(c) <= 2, and
     non-root leaves of B peel off without breaking 2m <= (l - 1)(n - 1) (l - 1 >= 2). Induced paths of B from c
     are induced in G. So if 2e(B) > (l - 1)(|B| - 1) for some l <= 8, E2-RG+(l) gives L_G(c) >= l + 1, and the
     single or double extension (degrees taken in G) gives:
       deg_G(c) >= l and avgdeg(G) <= l                                   ==> path >= avgdeg(G) + 2;
       deg_G(c) >= l, all G-neighbours of c of degree >= l + 1, avgdeg(G) <= l + 1  ==> path >= avgdeg(G) + 2.
     For radius 2 (B = G) this is Theorem R2. In general it needs a 2-ball at least as dense as G "minus one".
 Lean: radius2_B / radius2_C take the rooted bound at c in G as hypothesis; (a) is radius2_C with l = 6 plus
 RG+(6) (paper). The ball restriction in (b) is not formalised.

## 6. Small root degree is free (03:25 CET)
In the E2 setting each N2 vertex has at most one H-neighbour per class and none in its own class (C4 through the
parent, triangle), so s <= a - 1 and X <= (a - 1) b. Hence E2-RG+(l) holds outright when a = deg(r) <= l - 2
(X <= (l - 3) b). Any minimal counterexample to E2-RG+(l) has deg(r) >= l - 1; the radius-2 application uses
deg(c) >= l anyway, so this does not enlarge Theorem R2, but it removes the low-root case from any future
E2-RG+(l) proof for general l.
