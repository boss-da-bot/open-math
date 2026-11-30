# S9 (G5 for average degree in (8, 9]): reduction to local lemmas, feasibility (2026-11-30, PAPER, EVIDENCE)

S9: every graph of girth >= 5 with 2m > 8n has an induced path on 11 vertices. STATUS: the reduction below has the
same shape as s8_reduction.md, but it needs E2-RG+(9), which is OPEN on paper (search/rgplus/e2_rgplus9_partial.md:
s = 7, 8 open), and a depth lemma L0_9 that is probably out of reach on this box. So S9 is NOT proved by this file
even if every SAT run below comes back UNSAT.

## Minimal counterexample (proved, same arguments as proof.md section 1 with k = 9)
G girth >= 5, 2m > 8n, no induced P11, n minimal. Then connected; delta >= 5 (deg v <= 4: 2(m - deg v) > 8(n - 1));
some h has deg h >= 9; L(h) <= 9 (single extension: >= 8 other neighbours, v2 blocks none, v3..v9 block <= 7).
Deletable sets: an induced tree X with sum_X (5 - deg) + ... (e_inc(X) <= 4|X|) is deletable; in particular no two
adjacent degree-5 vertices (e_inc = 9 = 4.5 * 2 > 8: NOT deletable, unlike k = 8). [At k = 9 the edge rule fails:
two adjacent degree-5 vertices have e_inc = 9 > 8 = 4 * 2. Only sets with e_inc(X) <= 4|X| delete.]

## Layer count (proved identity, proof.md section 2)
Assume N4(h) empty (L0_9). B = {h} u N1 u N2. 2m = 2e(B) + sum_{N3} (deg + u).
E2-RG+(9) (OPEN) after leaf trimming would give 2e(B) <= 8(|B| - 1) (strong form: sum_{N2} s <= 6|N2|, slack 6|N1|).
If moreover deg(t) + u(t) <= 8 on N3, then 2m <= 8(n - 1) < 8n: contradiction.

## The local lemmas (delta >= 5, so deg + u <= 8 needs u <= 3)
- L0_9: N4(h) empty.
- L1_9: no t in N3 with u >= 4 (deg >= 5, so always deg + u >= 9).    spec k9/spec_s9_u4.py
- L2_9: no t in N3 with u = 3 and deg >= 6.                            spec k9/spec_s9_u3.py
- L3_9: no t in N3 with u = 2 and deg >= 7.                            spec k9/spec_s9_u2.py
- L4_9: no t in N3 with u = 1 and deg >= 8.                            not encoded (see feasibility)
(u = 3, deg 5 has deg + u = 8 and is allowed.) Plus E2-RG+(9) (paper, open).

## Feasibility on this box (8 cores, 15 GB), estimated from the S8 runs
| lemma | S8 analogue | S8 cost | S9 model vs S8 | estimate |
|---|---|---|---|---|
| L1_9 | u4x: 468k path clauses, 1107 s, drat-trim 4174 s | 156 vs 90 labelled+slot vertices, paths one longer | hours; running |
| L2_9 | u3x: 1.94M path clauses, drat-trim 4.7 h | 143 vs 84 | likely 10+ h solve, proof check beyond 1 day; running (4 h cap) |
| L3_9 | u2y: 12.7M-clause CNF, LRAT 111 s | 202 vs 114 | likely OOM at 3.5 GB as a single run; running (4 h cap), will need a split |
| L4_9 | u1y unresolved after 4 h; needed a 30-case split | F = 7 extra neighbours vs 6, more parent patterns | INFEASIBLE here (est. days to weeks) |
| L0_9 | n4b unresolved after 4 h; needed 96 leaves (~4 h solving + DRAT checks) | delta 5: y's slot tree 4 + 16 + 64 vs 3 + 9 + 27 | INFEASIBLE here (est. weeks); also unclear it is TRUE: the proved depth bound grew from ecc <= 2 (k = 7) to ecc <= 3 (k = 8), so k = 9 may need N5 empty and lemmas on two layers |
| E2-RG+(9) | paper (refereed) at l = 8 | - | open on paper; not a SAT problem as stated |

Verdict: S9 by computer in the S8 way is not feasible on this box. What is feasible is evidence on L1_9-L3_9 and the
S7/S8/S9 comparison (patterns.md section 9).
