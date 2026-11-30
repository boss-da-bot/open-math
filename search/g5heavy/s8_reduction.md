# S8 (G5 for average degree in (7, 8]): reduction to finite local lemmas (2026-11-29, PAPER, not refereed)

S8: every graph of girth >= 5 with 2m > 7n has an induced path on 10 vertices. With S7 this would give G5 for
average degree <= 8. STATUS: the reduction below is PAPER (same pattern as s7_proof.md, which was refereed
CORRECT in REVIEW_S7.md); the local lemmas L0-L4 are SAT-VERIFIED as of 2026-11-30 03:26 CET (every certificate
checked by drat-trim or lrat-check; table and reproduction commands in README.md). So S8 holds provided this
reduction and the local encodings (spec files, check_loc2.py / check2.py) are correct. Adversarial review
2026-11-30 (review.md): reduction re-derived, encodings audited and tested, no HIGH gap; not yet an external referee.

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

## The local lemmas (each a finite question; certified instances, see README.md and review.md)
- L0: N4(h) is empty. Certified as the 96 leaves in split/L0_leaves.txt (split/spec_n4t_*, split/spec_n4u_*,
  base spec_s8_n4b.py; generators gen_n4t.py, gen_n4u.py; coverage audit_l0.py, review/audit_splits.py).
- L1: no t in N3 with u >= 4. Certified: spec_s8_u4x.py (spec_s8_a4x.py = redundant degree-4 subcase).
- L2: no t in N3 with u = 3 and deg >= 5. Certified: spec_s8_u3x.py.
- L3: no t in N3 with u = 2 and deg >= 6. Certified: spec_s8_u2y.py.
- L4: no t in N3 with u = 1 and deg >= 7. Certified as the 30 cases split/spec_u1s_* (gen_u1split.py; case 6_p6
  via 6_p6_d), base spec_s8_u1y.py.
Dependency: the L2, L3, L4 specs place t's non-N2 neighbours in N3, which uses L0; the L0 specs use none of L1-L4.
(Older names spec_s8_n4.py, u4.py, u3.py, u2.py, u1.py are superseded attempts and are not used.)
L0-L4 => S8. Weaker sufficient condition: sum_{N3} (deg + u - 7) <= 5|N1| + 6 (the E2 slack is unused so far).

## Evidence before the grind-8 round (historical, superseded by README.md)
- Every S8 spec is UNRESOLVED after 10^4 to 5 * 10^4 CEGAR rounds (memory-limited). Small relaxations of L1
  (deg 4) and L2 (deg 5) with leaf slots are SAT; their witnesses use degree-1 leaves, so they only show the radius
  is too small, not that the lemmas fail.
- For comparison, the S7 analogues are fast: main lemma 1144 rounds, u = 2 lemma 7146 rounds, u = 1 lemma 11239.
