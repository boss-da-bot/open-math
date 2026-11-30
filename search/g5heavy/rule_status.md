# The conjectured general rule: status (2026-11-30, PAPER). RESULT: NOT PROVED for any k >= 9.

Rule (patterns.md section 9), at a heavy root h (deg h >= k) of the S_k minimal counterexample:
 (G1) ecc(h) <= k - 5;  (G2) every last-layer vertex has u <= 2;  (G3) deg + u <= k - 1 on the last layer.

## 1. What kind of statement this is (proved)
The k = 7, 8 proofs of G1-G3 use only local hypotheses: girth >= 5, no induced P_{k+2}, min degree >= ceil(k/2),
and a vertex h with deg h >= k (hence L(h) <= k). Density (2m > (k - 1) n) is used only at the very end, in the
layer count. So G1-G3 are claims about the class
   C_k = { girth >= 5, delta >= ceil(k/2), no induced P_{k+2}, some vertex of degree >= k },
and a single real graph in C_k violating one of them would refute that part of the rule as a local statement
(it would not refute G5).

## 2. Brute force on real graphs: not possible in practice
general/ck_search.c builds random girth-5 graphs with min degree 4-6 and 1-3 hubs (n = 20..79) and asks whether
some k satisfies L - 1 <= k <= min(2 delta, Delta) (L = longest induced path). In ~340 graphs, none did: random
graphs always had induced paths of at least min(2 delta, Delta) + 2 vertices. Members of C_k are rare (possibly
none exist for some k), so G1-G3 cannot be sanity-checked on real graphs this way; only the SAT relaxations test
them (k = 7, 8 certified; k = 9: see section 3 and opt/NOTES.md).

## 3. Where a hand proof fails (exact step)
- Step 0 already fails: there is no human-readable proof of G1, G2 or G3 even at k = 8. The k = 8 proofs are SAT
  certificates with 10^5 to 10^6 path clauses (L1: 468k, L2: 1.94M, L0: 96 split leaves). A k-uniform proof
  must at least reproduce these, and no short argument for any of them is known.
- What the hand tools give. End rule (e2_allk.md Lemma E / small_cases.md): a non-extendable rooted path ending at
  x has >= deg(x) + 2 vertices; with L(h) <= k this gives deg(x) <= k - 2 at such ends and ecc(h) <= k - 2, far from
  G1. Lemma B / Lemma K give contact structure for rooted k-paths, but G2 is about short configurations
  (h p_i x_i t: 4 vertices), and turning them into k-paths needs k - 4 further steps that L(h) <= k controls
  (the "main risk" of proof.md section 5).
- G1 rests on two data points (ecc <= 2 at k = 7, <= 3 at k = 8). Nothing forces ecc <= k - 5 rather than, e.g.,
  a bound that stops growing.
- G2 is supported at k = 8 by L1, L2 (certified) and the u = 3, degree-4 control (UNSAT, not certified). At k = 9
  it is supported by nothing. Update 13:20 CET (opt/NOTES.md): with symmetry breaking and parent chains, the k = 9
  local relaxation for u = 3 (L2_9) is SAT. The witness is valid (girth >= 5, no induced P11, no rooted 10-path,
  correct layers), but its slot leaves have degree 1. So at the S8 slot depth the local method cannot prove G2 for
  k = 9. This is not a counterexample to G2 (a real MC has min degree >= 5 everywhere). It does show that the k = 9
  proof needs deeper neighbourhoods. A depth+1 run (N = 437) is going, cap 19:15 CET. The earlier 4 h "blowup" runs
  were on a satisfiable relaxation.

## 4. Proved in this round (all k)
Lemma E (end rule), Theorem R (E2*(k) reduces to balls with a rooted k-path, given E2-RG+(k - 1)), Lemma K
(contact lemma, needs L(h) <= k), all in e2_allk.md, brute-force checked. Lemma B and Corollary B' (proof.md).
