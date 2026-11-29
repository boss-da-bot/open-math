# Referee report on the overnight search/rgplus proofs (2026-11-29, 05:30-07:00 CET)

Reviewer: a second reader who did not write the proofs. Method: every lemma below was re-derived chord by chord
(each "this path is induced" claim re-checked: triangle, C4, or a layer jump), every counting step redone, and every
finite-checkable statement tested by new programs in search/rgplus/review/ (sources only; outputs summarised here).
No Gemini calls. Nothing in fc/ or lean/ was touched.

Verdict scale: CORRECT (re-derived, no gap), CORRECT* (true and the argument works, but a sentence is wrong, missing
or stronger than needed; fix given), GAP (argument incomplete), WRONG (false statement or broken step).

## 0. Bottom line

* Nothing I checked is WRONG. I found no GAP that changes a claim. There are four CORRECT* items (wording or a
  hypothesis that is stronger than needed), listed in section 5.
* "G5 holds for avgdeg <= 6" survives: RG+(4), RG+(5), RG+(6) and the extension argument all re-derived.
* Theorem R2 (radius2_theorem.md, commit 28c8838) survives as stated, with its centre conditions. The paper inputs
  E2-RG+(7), E2-RG+(8) and the double extension are correct.
* The SHORT summary "radius-2 graphs are covered up to average degree 9" (used in the overnight chat updates) is an
  OVERSTATEMENT. What is proven is:
    - a <= 6: every radius-2 triangle-free C4-free graph (min degree >= 2; otherwise pass to the 2-core);
    - 6 < a <= 8: only if some centre c has deg(c) >= ceil(a)  [case (B)], or deg(c) >= l and all neighbours of c
      have degree >= l + 1 for l = ceil(a) - 1  [case (C)];
    - 8 < a <= 9: only if some centre has degree >= 8 and all its neighbours have degree >= 9  [case (C), l = 8].
  Radius-2 graphs with 6 < a <= 9 whose centres have low degree are NOT covered, nor is anything with a > 9.
* The 7 explicit family graphs (c9a2dba "family covered") are covered by the paper theorems as claimed (coverage
  table re-run), and independently: famcheck.py finds explicit induced paths far longer than rad + l in each of them
  (lengths 12..32 against targets 7..11), so for those 7 graphs 133 holds by direct computation, no theory needed.
* k4_n4.md (Theorem N4: ecc <= 3; Theorem "N3 degree exactly 4" under (H4); lemma omicron; component-count reduction):
  every lemma re-derived, all CORRECT (one CORRECT* remark). These are structural facts about a minimal
  counterexample to RG+(7); they do not prove RG+(7) and do not change any coverage claim.

## 1. Computer checks (new, search/rgplus/review/)

| program | what it checks | range | result |
|---|---|---|---|
| rgcheck.c | RG+: 2m <= (L(r) - 1)(n - 1) for every root whose other vertices have degree >= 2 (all radii; E2 roots separately) | all connected girth >= 5 graphs, n <= 16 (geng -ctf; n = 16: 17,772,647 graphs, 54,357,612 admissible roots) | 0 failures; min slack at each L grows with L (n = 16: L = 6: 25, L = 8: 49) |
| rgcheck.c | single extension: induced path from c on L0 >= 3 vertices, deg(c) >= L0 - 1 => extends at c | same, every vertex, every induced path | 0 failures |
| rgcheck.c | double extension WITHOUT the ecc(c) <= 2 hypothesis: deg(c) >= L0 - 1 and all neighbours of c of degree >= L0 => y z c P induced | same; n = 16: 561,408,204 premises, 561,003,809 of them at roots of eccentricity >= 3 | 0 failures |
| rgcheck.c | G5 (min degree >= 2): longest induced path >= avgdeg + 2 | same | 0 failures |
| e2scheck.c | E2S(l) strong form: ecc(r) <= 2, no degree condition, X = sum_{N2} s <= (L(r) - 3)|N2| | every ecc-2 root, n <= 16 (176k roots at n = 16) | 0 failures; tight (slack 0) only for L <= 5 |
| e2lemmas.c | the general (non-minimal) local lemmas inside the E2 proofs, on annealed dense E2 graphs with L(r) <= l verified at test time: T7 = Step 2 (F1 + F2) of e2_rgplus7_proof.md; T8 = Lemma C of e2_rgplus8_proof.md | a = 8..11 classes of 3..5 children, 60 seeds each | see section 6 |
| famcheck.py | the 7 rad-2 family graphs: girth, radius, explicit induced path vs rad + l | 7 graphs | all OK by direct computation |

Caveat (important): small graphs are far from tight for L >= 6 (minimum slack 25 at L = 6 for n = 16), so the
exhaustive checks cannot stress RG+(6), E2-RG+(7), E2-RG+(8); they only rule out gross errors. The minimal
counterexamples the proofs talk about do not exist in this range. Everything above L = 5 rests on the hand re-check.

Note on my own tooling: a first run of e2lemmas.c reported one T7 "failure"; it came from a state where an edge
deletion had raised L(r) to 8 (deleting a chord can lengthen induced paths). The program now re-verifies L(r) <= l
before every test and on every deletion; the reported state was not a counterexample.

## 2. Lemmas behind "G5 for avgdeg <= 6" (small_cases.md, rgplus6_proof.md)

| item | verdict | notes |
|---|---|---|
| Basic facts, end rule (E), eccentricity <= l - 2 | CORRECT | |
| RG+(L = 3), RG+(L = 4) (2m = 3(n - 1) - |N1|) | CORRECT | H = perfect matching argument re-derived |
| RG+(L = 5) ((a), (b), (c), count, charging) | CORRECT | the needed inequality is 2e22 + 2 sum_B (t_x - 2) <= 2|N2| + |N1|; the file proves the stronger "<= 2|N2|"; every N2 vertex receives <= 2 checked case by case |
| Reducibility lemma (any l >= 5), rgplus6 Step 1 | CORRECT | prefix v_0..v_{d-2} is at distance <= d - 2, K at >= d, so no chord; K_0 and K + x stay in the class; edge sum exact |
| (R1) threads, incl. u = w cases | CORRECT | all four sub-cases re-counted (t + 1, t + 2, t + t' + 2 edges) |
| (R2) no adjacent non-root degree-3 pair | CORRECT | |
| (R3) ecc(r) <= 3 | CORRECT | pigeonhole on 3 indices j forces p_j = p_j', then a 4-cycle |
| Degree form Phi <= 3|N1| | CORRECT | |
| Lemma A (N3 degree <= 4): (a1), (a2), (b1), (b2), case S(y) nonempty, case S(y) empty | CORRECT | needs only t >= 4 in the last case |
| Lemma B (N2 degree >= 5 => degree 5, (2,2) shape, children of degree 3): F1-F4, (i), (ii), (iii) | CORRECT | in (iii), w is position 4 of r q_j u_j w u_i b, so it is not a slot; the file's slot list is right |
| Discharging | CORRECT | degree-5 N2 vertex ends at <= 1 - 4/3 |
| G5 for avgdeg <= 6 (rgplus6 "Consequences", small_cases "Consequence") | CORRECT* | see 5.4 (D = 3 wording); the 2-core reduction (m >= n so leaf deletion does not lower avgdeg) is fine |

## 3. Lemmas behind Theorem R2 (radius2_theorem.md, double_extension.md, e2_rgplus7_proof.md, e2_rgplus8_proof.md)

| item | verdict | notes |
|---|---|---|
| Single extension at c | CORRECT | needs L0 >= 3 (for L0 = 2 a leaf c is a counterexample; R2 only uses L0 >= 6) |
| Double extension (double_extension.md) | CORRECT* | the hypothesis ecc(c) <= 2 is not needed, see 5.1; Lean's OpenMath.DoubleExt.double_extension already has no eccentricity hypothesis |
| E2-RG+(7): edge count, Step 1 (peeling) | CORRECT | |
| E2-RG+(7) Step 2 (s <= 5): F1 chord list, F2 blocking (<= 3 indices), the C(P)/C(q_i)/S(w) split | CORRECT | |
| E2-RG+(7) Step 3 (a)-(c), |V2(w)| >= 10 | CORRECT | |
| E2-RG+(7) Step 4 discharging (receiver gets <= 6/10) | CORRECT | |
| E2-RG+(8): (M1), (M2) | CORRECT | childless parents cost 1 each, budget 3.5 per vertex |
| E2-RG+(8): F1 chord list (pi(a) = pi(v) and a ~ u_i are 5-cycles, so allowed), F2 | CORRECT | |
| E2-RG+(8) Lemma C | CORRECT* | last sentence ("U = 1 => all five conditions hold") is true only for s(w) = 7; it is used only there. See 5.2 |
| E2-RG+(8) Step 1 (s <= 7), Step 2 (s = 7 => V2 low) | CORRECT | the re-chained (i, x, c, b) and (k, c, b, v) are induced (checked) |
| E2-RG+(8) Step 3 (a)-(e) | CORRECT | (c) argues U = 1 directly (four conditions on five indices), not via the Lemma C sentence; (d) index bookkeeping re-done: pairs force rho(v1) = a4, then contradiction |
| E2-RG+(8) Step 4 | CORRECT | two high vertices never share a neighbour; a low vertex gets <= 4/5 |
| Theorem R2 (A), (B), (C) | CORRECT | a > l - 1 gives 2m > (l - 1)n > (l - 1)(n - 1); (B) one extension, (C) two |
| Consequence for WOWII 133 | CORRECT, but see section 0 for the exact scope | apply to the 2-core if G has leaves: distances between core vertices are unchanged, avgdeg does not drop |

## 4. Other notes the coverage discussion uses

| item | verdict | notes |
|---|---|---|
| class_deletion.md (key inequality, averaging, Theorem B, Corollary) | CORRECT | X <= k b (a - 1)/(a - 2) and "<= k(a + b) iff b <= a(a - 2)" re-derived |
| rooted_class_deletion.md (key inequality, Theorem RCD, Corollary (i)) | CORRECT | the rearrangement to k|N2| <= k a(a - 2) + 2(a - k - 2)|N3+| re-done |
| rooted_class_deletion.md Corollary (ii) | CORRECT* | uses the double extension at a root of any eccentricity; fine with the general lemma (5.1) |
| general_radius2.md section 1 (conditional theorem), 3 (ii) parent-rooted bound, 5 (b) dense 2-ball, 6 (s <= a - 1) | CORRECT | |
| general_radius2.md section 5 (a) (any radius, 6 < a <= 7) | CORRECT* | same as above: needs the eccentricity-free double extension (5.1) |
| general_radius2.md section 2 (k-fold extension) | not re-derived | not used by any claim |
| rgplus7_partial.md (P1), (P2), (D1), (D2), (L1), (L2), Lemma A7 (N4 degree <= 5), (Q1) | CORRECT | (Q2)-(Q4) are necessary conditions only, not re-derived |
| E2S(l) strong form (e2_rgplus9_partial.md; used for l = 7 in k4_n4.md and rgplus7_state.md) | CORRECT* | see 5.3: the E2-RG+(7)/(8) proofs prove it once one notes that their peeling and (M2) steps preserve the strong form; no deletion of s = 0 vertices is needed. Exhaustive check n <= 16: no failure |
| e2_rgplus9_partial.md: (Red), (M1), (M2), Lemma C_l, l = 9 Step 1 (s <= 9, five re-chained chains, 5-cycle of s = 4 vertices), Step 2 (s = 9 => V2 has s <= 5) | CORRECT | all chains re-checked for chords |
| e2_rgplus9_partial.md s = 8 part (a)-(e) and the sigma = 7 discussion | not re-derived | partial and labelled open; no claim depends on it |

## 5. Corrections (CORRECT* items)

5.1 double_extension.md, line 3 and line 6. The lemma does not need ecc(c) <= 2. Proof without it: write the path as
c p1 a1 .. aj. Every a_i is non-adjacent to c, so a_i is not in N1; a1 is in N2 with parent p1. A neighbour z of c is
adjacent to a path vertex a_i only if a_i is in N2 with parent z, so at most 1 + (j - 1) = j neighbours of c are p1 or
such a parent; pick z among the other >= 1. Every y in N(z) - c lies in N2, is not adjacent to c, not adjacent to p1
(a C4 c p1 y z), and each a_i (at distance 2, 3 or more from c) is adjacent to at most one vertex of N(z) - c (C4
through z). So among the >= j + 1 choices of y one is adjacent to no a_i, and y z c p1 a1 .. aj is induced.
This is exactly what lean/OpenMath/DoubleExt.lean (double_extension) proves, with no eccentricity hypothesis.
rgcheck.c confirms it on every rooted path in every girth-5 graph with n <= 16, mostly at eccentricity >= 3.
Consequence: general_radius2.md section 5 (a) (line 56) and rooted_class_deletion.md Corollary (ii) (line 35), which
apply the double extension at roots of any eccentricity, are fine once they cite the general form.

5.2 e2_rgplus8_proof.md, line 32: "If U = 1, all five blocking conditions hold with distinct indices" holds when
s(w) = 7 (six other indices, five blocked). For s(w) = 6, U = 1 means only four indices are blocked. The sentence is
only used in Step 2 (s(w) = 7); Step 3 (s(w) = 6) counts conditions directly. Suggested wording: "If s(w) = 7 and
U = 1, ...".

5.3 k4_n4.md, line 52, and rgplus7_state.md ("E2S(7) strong ... valid for every ecc-2 rooted graph"): the strong form
sum_{N2} s <= 4|N2| is what Steps 2-4 of e2_rgplus7_proof.md prove, but Step 1 there is written for the weak form.
For the strong form take a counterexample with |N2| minimal: deleting an N2 vertex with s <= 2 lowers X by 2s <= 4
and |N2| by 1, so s >= 3 in the minimal one, and Steps 2-4 apply verbatim. No degree condition and no deletion of
s = 0 vertices is needed (they only add slack). Similarly E2S(8) (k = 5): (M1) 2s <= 5 for s <= 2, (M2) 2(6 - 1) <= 10.
Also, in k4_n4.md lines 192-193 the "E2S(7) strong" bound for the ball is an identity
(2e(ball) = 2|N1| + 2|N2| + sum s); the strong form is only needed to know 4|N2| - sum s >= 0.

5.4 small_cases.md, line 52, D = 3: the 4-vertex path x u w z has D + 1 vertices; the next sentence's extension at x
(x has degree >= 3, at most one neighbour blocked) is what gives D + 2 = 5. The extension sentence is written only
for D = 4, 5 but applies to D = 3 as well. Harmless.

5.5 (remark, not an error) k4_n4.md line 25, (B2): for b in U(c) the path r pi(a) a b c x is induced for every
a in S(b) (a ~ x would be the C4 a b c x), so in fact S(b) is empty, not just "inside A_x"; hence |D(b)| >= 3.

## 6. k4_n4.md lemma by lemma (all under (H4): girth >= 5, non-root degrees >= 4, L(r) <= 7)

| lemma | verdict |
|---|---|
| prerequisites from rgplus7_partial.md: ecc <= 4, G[N4] matching, |U(y)| >= 3, D(x_i) = {y} | CORRECT |
| (B*) | CORRECT |
| (B1), (B2) | CORRECT (see 5.5) |
| (End): i-end shape, deg(v) = 4, "nothing touches a" via (B1) | CORRECT |
| (M), Lemma X, Corollary | CORRECT |
| Lemma S, Theorem N4 (N4 empty) | CORRECT |
| Lemma U6 | CORRECT |
| (b1), (b2) | CORRECT ((b3) is only described, not used in a way I needed to check) |
| beta, gamma, delta, epsilon, theta | CORRECT (gamma: two valid x force the "touch x" vertex to touch both, or two neighbours of w on y: C4 either way) |
| kappa (Steps 1, 2), lambda (i)-(iii), mu (i)-(iv) | CORRECT |
| Theorem A7 (N3 degree >= 5 => no N3 neighbour) | CORRECT (epsilon is redundant given kappa) |
| nu (1)-(3), xi | CORRECT |
| THEOREM "every N3 vertex has degree 4" | CORRECT on paper |
| Component count sum_{N3}(|U| - 2) = 2 c3, e_inc(T) = 3|T| + 1 | CORRECT (needs (P2), i.e. the minimal counterexample, for G[N3] to be a forest) |
| Lemma omicron (components have diameter <= 3) and the diameter-3 shape | CORRECT |
| Remaining inequality c3 <= 2|N1| + (4|N2| - sum s)/2 | correctly derived; OPEN, as the file says |

Not finite-checkable: (H4) graphs seem not to exist at all (search/dense/README.md: none found; the Robertson graph,
the only girth-5 4-regular graph on 19 vertices, has min L = 9). So these lemmas are statements about a class that is
conjecturally empty, and the check is by reading only.

## 7. Results of the local-lemma stress test (e2lemmas.c)

Instances: E2 rooted graphs (root, a classes of 3..5 children, random H-edges kept only if girth >= 5 and
L(r) <= l, with 70% of proposals at three hub vertices to create high s). L(r) <= l is re-verified before each test.
Two batches (60 seeds and 40 seeds per (l, a, cs), a = 8..11, cs = 3..5):
- T7 (E2-RG+(7) Step 2, F1 + F2 conclusion): 135,068 premises (w with s >= 5, triples (i, v, b) with an unblocked
  index), 0 failures.
- T8 (E2-RG+(8) Lemma C): 112,705 premises (chains with U >= 1; 89,621 with U >= 2), 0 failures.
- Lemma C_l of e2_rgplus9_partial.md (both the U >= 2 and the U = 1 claims): l = 7: 53,830 chains, l = 8: 47,735,
  l = 9: 148,793; 0 failures.
- Control (same generator but states only with L(r) <= l + 2, lemmas tested for l): failures in about half to
  three quarters of the premises (e.g. l = 9: 6,512 of 12,523), so the tests can detect a false lemma.
These lemmas are statements about every graph with L(r) <= l, not only minimal counterexamples, which is why they can
be tested at all. The minimality steps ((M1), (M2), peeling, discharging) can only be checked by reading.

## 8. How to rerun

    cd search/rgplus/review
    gcc -O2 -o rgcheck rgcheck.c && nauty-geng -ctfq 14 | ./rgcheck        (n = 16: split with res/mod 0/8 .. 7/8)
    gcc -O2 -o e2scheck e2scheck.c && nauty-geng -ctfq 16 | ./e2scheck
    gcc -O2 -o e2lemmas e2lemmas.c && ./e2lemmas 9 11 4 3000000 3         (args: l a cs iters seed [lgen for control])
    python3 famcheck.py ../../rad2/t_*.txt
