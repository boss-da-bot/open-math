# Double extension at a radius-2 centre (paper, 2026-11-29 03:09 CET)

Lemma. Let G have girth >= 5 and c a vertex with ecc(c) <= 2. If c starts an induced path on L0 >= 3 vertices,
deg(c) >= L0 - 1, and every neighbour of c has degree >= L0, then G has an induced path on L0 + 2 vertices.
Proof. The path is c p1 a1 .. aj with j = L0 - 2: p1 in N1, and every later vertex is in N2 (a vertex of N1 would
be adjacent to c; there is no N3). Each a_i has exactly one neighbour in N1 (two give a C4 through c), and
pi(a1) = p1, so at most 1 + (j - 1) = j neighbours of c are p1 or a parent of some a_i. Since deg(c) >= j + 1, pick
z in N(c) outside them. z has deg(z) - 1 >= j + 1 neighbours other than c, all in N2, and each a_i is adjacent to at
most one of them (two would give a C4 through z), so some y in N(z) - c has no neighbour among the a_i.
y z c p1 a1 .. aj is induced: y is not adjacent to c (N2), to p1 (two N1 neighbours, C4 through c) or to any a_i
(choice); z is not adjacent to p1 (N1 is independent) or to any a_i (choice); the rest is the original path. QED.

Corollary. Let G be connected, girth >= 5, min degree >= 2, with a vertex c of eccentricity 2, and l in {7, 8}
(E2-RG+(l) proven) with l - 1 < avgdeg <= l + 1. If deg(c) >= l and every neighbour of c has degree >= l + 1,
then G has an induced path on >= avgdeg + 2 vertices (G5), hence WOWII 133 when G is also triangle-free and
C4-free of radius 2.
Proof. avgdeg > l - 1 gives 2m > (l - 1)(n - 1), so L(c) >= l + 1 by E2-RG+(l). Apply the lemma with L0 = l + 1:
a path on l + 3 >= avgdeg + 2 vertices.

Rad-2 family: t_12_10 (avgdeg 8.105, l = 8: 2m = 1078 > 7 * 132 = 924, deg(c) = 12 >= 8, neighbours of c
have degree 11 >= 9) is covered. With this, all 7 family graphs are covered by paper theorems
(search/rad2/coverage_table.md).
