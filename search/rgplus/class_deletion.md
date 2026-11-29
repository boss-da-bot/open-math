# Class-deletion lemma: E2-RG+(l) from RG+(l - 2) when |N2| <= |N1|(|N1| - 2) (paper, 2026-11-29 02:57 CET)

Status: paper proof, short; numerically sanity-checked (ballcheck.py, 2225 random rooted girth-5 graphs with
ecc(r) = 2, l = L(r): no failure of the key inequality or of the consequence). Not in Lean.

## Setting
(R, r) rooted, girth >= 5, connected, ecc(r) <= 2, non-root degrees >= 2, L(r) <= l. a = |N1|, b = |N2|,
H = R[N2], s = deg_H, X = sum_{N2} s = 2e(H), k = l - 3. Goal (E2-RG+(l)): X <= k(a + b).

## Lemma (rooted balls avoid siblings)
For P in N1, y in C(P) and a set K of N2 vertices containing no vertex of C(P): every induced path
y x1 .. xj inside H[K + y] extends to the induced path r P y x1 .. xj in R (P has no neighbour in K, r has none
in N2). So L_{H[K+y]}(y) <= l - 2.

## Key inequality
Assume RG+(l - 2) holds for all rooted girth-5 graphs (true for l - 2 <= 6: rgplus6_proof.md and the l <= 5
cases). Leaves are harmless: peeling a non-root leaf removes 1 edge and 1 vertex, and l - 3 >= 2.
Let H be connected and P in N1. Every component K of H - C(P) has a neighbour y_K in C(P) (H connected).
By the lemma and RG+(l - 2) on H[K + y_K] rooted at y_K:  2e(H[K + y_K]) <= k|K|.
The edges of H not covered this way all meet C(P), and there are at most sum_{y in C(P)} s(y) of them. Hence
   X <= k(b - |C(P)|) + 2 sum_{C(P)} s = k b + sum_{y in C(P)} (2 s(y) - k).
## Averaging over P
sum over P of sum_{C(P)} (2s - k) = 2X - k b, so some P gives at most (2X - kb)/a, and
   X (1 - 2/a) <= k b (1 - 1/a),  i.e.  X <= k b (a - 1)/(a - 2)   (a >= 3).
This is <= k(a + b) exactly when b <= a(a - 2).

## Theorem B
If H is connected and |N2| <= |N1|(|N1| - 2), then E2-RG+(l) holds for every l <= 8 (it uses RG+(6)).
With full RG+(l - 2) it would hold for that l.

## Consequence for the rad-2 family (centre shortcut, see e2_rgplus7_proof.md)
Script check (centre 0): t_15_6: a 15, b 90 <= 195, H connected, D = 8. t_20_5: a 20, b 100 <= 360, H connected,
D = 8. Both covered: G5 and WOWII 133 hold for them by theorem (avgdeg 7.34, 7.59).
In tree2(D, t) terms the condition is t <= D - 2.
t_12_10 (a 12, b 120 = a(a - 2), D = 9) would follow from full RG+(7). t_8_12 (b 96 > 48) is not covered.

## Corollary (G5 and 133, radius 2)
Let G be connected, girth >= 5, min degree >= 2, D = ceil(avgdeg(G)) <= 8, and c a vertex with ecc(c) = 2,
d = deg(c) >= D, G - N[c] connected and n - 1 - d <= d(d - 2). Then G has an induced path on >= avgdeg + 2
vertices (Theorem B at root c gives L(c) >= D + 1, then extend at c). For triangle-free C4-free G of radius 2 this
is WOWII 133. Without the size condition the same holds for D <= 7 (e2_rgplus7_proof.md).
Disconnected G - N[c]: the argument runs per component Q of H with a parent class meeting Q; components meeting
<= 2 classes are single vertices or edges. A sufficient condition is sum over components Q meeting a_Q >= 3
classes of |Q|/(a_Q - 2) <= |N1|.
