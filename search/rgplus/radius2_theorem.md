# What is proven for radius 2 (paper, collected 2026-11-29 03:14 CET)

Paper proofs in search/rgplus. In Lean (lean/OpenMath/DoubleExt.lean, standard axioms, no sorry): single and
double extension, and the reduction steps radius2_B, radius2_C below for every l >= 2, with E2-RG+(l) at the
centre taken as a hypothesis. The E2-RG+(l) proofs themselves (l = 7, 8) and RG+(6) are paper only.

## Ingredients
- RG+(l) for l <= 6, any root (small_cases.md, rgplus6_proof.md).
- E2-RG+(7), E2-RG+(8): RG+ for roots of eccentricity <= 2 (e2_rgplus7_proof.md, e2_rgplus8_proof.md).
  Write E2-RG+(l) for l <= 6 too (special case of RG+(l)).
- Single extension (end rule at the root): an induced path from c on L0 vertices extends at c when
  deg(c) >= L0 - 1.
- Double extension (double_extension.md): it extends by two at c (a fresh neighbour z of c, then a child of z)
  when deg(c) >= L0 - 1 and every neighbour of c has degree >= L0.

## Theorem R2 (G5 at a vertex of eccentricity 2)
Let G be connected, girth >= 5, min degree >= 2, a = avgdeg(G), and c a vertex with ecc(c) <= 2.
G has an induced path on >= a + 2 vertices in each of these cases:
 (A) a <= 6 (no condition on c; root at a maximum-degree vertex, full RG+(6));
 (B) a <= 8 and deg(c) >= ceil(a);
 (C) l - 1 < a <= l + 1 for some l in {5, 6, 7, 8}, deg(c) >= l, and every neighbour of c has degree >= l + 1.
Proof of (B), (C): a > l - 1 gives 2m > (l - 1)(n - 1), so E2-RG+(l) at root c gives L(c) >= l + 1.
(B) takes l = ceil(a) and one extension: l + 2 >= a + 2 vertices. (C) takes two extensions: l + 3 >= a + 2.
Leaves: if G has a cycle, deleting leaves does not lower a and keeps ecc(c) <= 2 for c (if c survives), but it can
lower degrees, so the conditions should be checked on the 2-core.

## Consequence for WOWII 133
For triangle-free C4-free graphs, l^chi_C4 = avgdeg, so a graph of radius 2 satisfying (A), (B) or (C) at one of
its centres satisfies 133 (path >= rad + l = 2 + a). This covers all 7 explicit family graphs (coverage_table.md).

## What is NOT covered, and what would cover it
- Radius-2 graphs with a > 9, or with 6 < a <= 9 where no centre has high enough degree (or high-degree
  neighbours). These need E2-RG+(l) for l >= 9 (for (B), (C)) or full RG+(l) for l >= 7 (to drop the centre
  conditions, rooting at a maximum-degree vertex instead).
- The infinite family tree2(D, t) has a about (2 e2 + 2(n-1))/n growing with D and t, so only its members with
  a <= 9 are covered. A proof of E2-RG+(l) for every l would cover every member (centre degree D >= a, and
  the centre's neighbours have degree t + 1).
- Method limits: the E2 proofs for l = 7, 8 are minimal-counterexample plus discharging arguments whose case work
  grows with l (chains of length l - 4, more blocking conditions). l = 9 loses the "two adjacent low vertices are
  reducible" fact (minimum s is 4 and two adjacent s = 4 vertices carry 9 > 8 edges); only cycles of s = 4
  vertices are reducible there.
