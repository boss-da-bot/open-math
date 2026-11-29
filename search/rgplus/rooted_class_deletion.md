# Rooted class deletion at any radius: RG+(l - 2) => RG+(l) at "balanced" roots (paper, 03:57 CET)

Status: paper proof (short, same as class_deletion.md but without the eccentricity hypothesis); numerically checked
(rootcd_check.py: 13,782 rooted cases with L(r) - 2 <= 6, key inequality never fails; consequence checked on 117
cases, never fails). Not in Lean.

## Setting
(R, r) connected, girth >= 5, non-root degrees >= 2, L(r) <= l, l >= 5, k = l - 3. a = |N1| >= 3,
N2 = depth 2, N3+ = depth >= 3, W = N2 u N3+, F = R[W], E = 2e(F). Then 2m = 2a + 2|N2| + E, n - 1 = a + |W|, so
RG+(l) at r is  E <= k a + (k + 2)|W| - 2|N2|.

## Key inequality (F connected)
Fix P in N1 (C(P) != {} since deg P >= 2 and N1 is independent). C(P) is independent in F (a triangle otherwise).
Each component K of F - C(P) has a neighbour y_K in C(P) (F connected). An induced path y_K x_1 .. x_j in
K + y_K extends to r P y_K x_1 .. x_j (P has no neighbour in K, r none in W), so L_{K + y_K}(y_K) <= l - 2, and
RG+(l - 2) (non-root leaves peel off since k >= 2) gives 2e(K) <= 2e(K + y_K) <= k|K|. The other edges of F meet
C(P). Hence  E <= k(|W| - |C(P)|) + 2 sum_{y in C(P)} deg_F(y).
Averaging over P: sum_P sum_{C(P)} (2 deg_F - k) = 2 D2 - k|N2| <= 2E - k|N2| (D2 = sum_{N2} deg_F <= E), so
  E <= k|W| + (2E - k|N2|)/a,  i.e.  E <= k(a|W| - |N2|)/(a - 2).

## Theorem RCD
If RG+(l - 2) holds, F = R - N[r] is connected, a >= 3 and
   |N2| <= a(a - 2) + 2(a - l + 1)|N3+|/(l - 3),
then 2m <= (l - 1)(n - 1).
Proof: k(a|W| - |N2|)/(a - 2) <= k a + (k + 2)|W| - 2|N2| rearranges to k|N2| <= k a(a - 2) + 2(a - k - 2)|N3+|.
With RG+(5), RG+(6) proven: RG+(7) and RG+(8) hold at every such root.
For a >= l - 1 the condition is implied by |N2| <= a(a - 2), i.e. (girth 5: |N2| = sum over N1 of (deg - 1))
  the average degree of the neighbours of r is at most deg(r) - 1.

## Corollary (G5 at any radius, avgdeg <= 9)
G connected, girth >= 5, min degree >= 2, a_G = avgdeg(G), c a vertex with d = deg(c), G - N[c] connected, and the
average degree of the neighbours of c at most d - 1.
 (i) If a_G <= 8 and d >= D = ceil(a_G): RG+(D) at c (D <= 6 known; D = 7, 8 by Theorem RCD) and 2m > (D - 1)(n - 1)
     give L(c) >= D + 1, and the single extension gives an induced path on D + 2 >= a_G + 2 vertices.
 (ii) If 8 < a_G <= 9, d >= 8 and every neighbour of c has degree >= 9: RG+(8) at c gives L(c) >= 9, the double
     extension gives 11 >= a_G + 2. (Here the neighbour-average condition needs d >= 10.)
For triangle-free C4-free G of radius 2 this is part of Theorem B / R2; the point is that no eccentricity bound is
needed. Lean: the extension steps are radius2_B / radius2_C (lean/OpenMath/DoubleExt.lean) with RGAt as hypothesis.
Disconnected G - N[c]: as in class_deletion.md, run the argument per component of F.
