# S8 (G5 for average degree in (7, 8]): reduction to finite local lemmas (2026-11-29, PAPER, not refereed)

S8: every graph of girth >= 5 with 2m > 7n has an induced path on 10 vertices. With S7 this would give G5 for
average degree <= 8. STATUS: the reduction below is PAPER (same pattern as s7_proof.md, which was refereed
CORRECT in REVIEW_S7.md); the local lemmas L0-L4 are SAT-VERIFIED as of 2026-11-30 03:26 CET (every certificate
checked by drat-trim or lrat-check; table and reproduction commands in README.md). So S8 holds provided this
reduction and the local encodings (spec files, check_loc2.py / check2.py) are correct; neither is refereed yet.

## Minimal counterexample
G girth >= 5, 2m > 7n, no induced P10, n minimal. Then
- connected; delta >= 4 (deg v <= 3: 2(m - deg v) > 7(n - 1));
- no two adjacent vertices of degree 4 (e_inc = 7 = 3.5 * 2, so deleting both keeps 2m' > 7n');
  more generally an induced tree X is deletable if sum_X (4.5 - deg) >= 1 (e.g. a degree-5 vertex has <= 2
  degree-4 neighbours);
- every h with deg h >= 8 has L(h) <= 8 (single extension: >= 7 other neighbours, v3 blocks none, v4..v9 block
  <= 6). Such h exists (max deg >= avg > 7). Fix it; N_i = layers from h.

## Layer count
Assume N4 is empty (lemma L0). B = {h} + N1 + N2; for t in N3, u = |N(t) & N2|, w = |N(t) & N3|.
2m = 2e(B) + sum_{N3} (2u + w) = 2e(B) + sum_{N3} (deg + u). G[B] connected, ecc <= 2, L <= 8; leaf trimming and
E2-RG+(8) (e2_rgplus8_proof.md, referee CORRECT; it proves sum_{N2} s <= 5|N2|) give
2e(B) <= 7(|B| - 1) - 5|N1|. So if deg(t) + u(t) <= 7 for all t in N3, then 2m <= 7(n - 1) - 5|N1| < 7n.

## The local lemmas (each a finite question; spec files in this folder)
- L0 (spec_s8_n4.py): N4(h) is empty.
- L1 (spec_s8_u4.py; deg-4 subcase spec_s8_a4*.py): no t in N3 with u >= 4.
- L2 (spec_s8_u3.py; deg-5 subcase spec_s8_b5*.py): no t in N3 with u = 3 and deg >= 5.
- L3 (spec_s8_u2.py): no t in N3 with u = 2 and deg >= 6.
- L4 (spec_s8_u1.py): no t in N3 with u = 1 and deg >= 7.
L0-L4 => S8. Weaker sufficient condition: sum_{N3} (deg + u - 7) <= 5|N1| + 6 (the E2 slack is unused so far).

## Evidence before the grind-8 round (historical, superseded by README.md)
- Every S8 spec is UNRESOLVED after 10^4 to 5 * 10^4 CEGAR rounds (memory-limited). Small relaxations of L1
  (deg 4) and L2 (deg 5) with leaf slots are SAT; their witnesses use degree-1 leaves, so they only show the radius
  is too small, not that the lemmas fail.
- For comparison, the S7 analogues are fast: main lemma 1144 rounds, u = 2 lemma 7146 rounds, u = 1 lemma 11239.
