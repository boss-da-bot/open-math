# E2-RG+(k) for all k: attempt (2026-11-30, PAPER). RESULT: NOT PROVED. Two reductions proved, one GAP.

Summary. E2-RG+(l) for every l is NOT proved here. Proved for every k: the reformulation (section 1), the end
rule (Lemma E), the fact that Lemma B cannot be used for E2-RG+(l) as stated but can for the weaker statement
E2*(k) that S_k actually needs (section 3), the reduction of E2*(k) to E2-RG+(k-1) plus the single case
"the ball contains a rooted k-vertex path" (Theorem R), and the contact lemma for that case (Lemma K).
GAP: the case L_B(h) = k (section 5). Consequence at k = 9: E2*(9) holds unless the ball of h contains an induced
rooted 9-vertex path (by Theorem R and the refereed E2-RG+(8)).

## 1. Setting and reformulation (proved)
(R, r) rooted, girth >= 5, ecc(r) <= 2. N1 = a vertices, N2 = b vertices, H = R[N2], s(w) = deg_H(w), X = sum s.
For w in N2, pi(w) is its unique N1 neighbour (two would give a C4 through r); C(P) = children of P in N2.
Facts (girth): N1 is independent; C(P) is independent in H (triangle); two children of P have no common
H-neighbour (C4); an H-edge vw has pi(v) != pi(w).
Edge count: 2m = 2a + 2b + X and n - 1 = a + b, so
   E2-RG+(l):  2m <= (l - 1)(n - 1)   <=>   X <= (l - 3)(a + b);     strong form E2S(l): X <= (l - 3) b.
Rooted paths: an induced path from r is r, P, then an induced H-path w = x_0, x_1, .. with pi(x_i) != P for i >= 1
(r is adjacent to N1 only, so a rooted path never returns to N1). So L(r) <= l says: every induced H-path from w
that avoids C(pi(w)) - w has at most l - 2 vertices.

## 2. Lemma E, the end rule (proved; brute-force checked)
Let Q = r P x_0 .. x_j be an induced rooted path (j + 3 vertices) that cannot be extended at x_j. Then
s(x_j) <= j = |Q| - 3. In particular every vertex that ends a non-extendable rooted path has s <= l - 3.
Proof. Every H-neighbour y of x_j other than x_{j-1} is blocked, i.e. adjacent to a vertex of Q - x_j other than
x_j itself (y on Q would be a chord). Not r (y in N2). Adjacent to x_{j-1}: triangle. To x_{j-2}: C4. To P (y in
C(P)): the cycle P x_0 .. x_j y has j + 3 vertices, so this needs j >= 2, and at most one such y (two children of
P adjacent to x_j: C4). To x_i with i <= j - 3: at most one y per i (C4). So for j >= 2,
s(x_j) <= 1 (x_{j-1}) + 1 (class) + (j - 2) = j; for j = 1, s <= 1; for j = 0, s = 0 (an H-neighbour of x_0 is
never in C(P), so it always extends). QED.
Check: general/check_contact.py (random girth >= 5 graphs, n = 10..18, every root, every non-extendable path inside
the ball): 86,237 paths, 0 failures (general/kc_*.log).

## 3. Lemma B does not prove E2-RG+(l); what S_k needs is weaker (proved)
E2-RG+(l) is a purely rooted statement: R is any rooted graph with L(r) <= l, and it may contain long induced
paths that avoid r. Lemma B (proof.md section 3) uses that the WHOLE graph has no induced P_{k+2} (the double
extension y z h v_1 .. v_{k-1} is a path avoiding nothing). So Lemma B gives nothing for E2-RG+(l) as stated.
(Data: u4x with rooted clauses only is SAT, review.md T4, so rooted-only statements are genuinely weaker.)
What the S_k proof uses (s8_reduction.md, layer count) is only:
  E2*(k): G girth >= 5 with no induced P_{k+2}, h in G with deg h >= k, B = G[{h} u N1 u N2] after leaf trimming.
          Then 2e(B) <= (k - 1)(|B| - 1).
Here Lemma B applies (B is an induced subgraph, so induced paths of B are induced in G), and L_B(h) <= L(h) <= k
by single extension (proof.md M4).
Leaf trimming: removing a non-root vertex of B-degree 1 removes 1 edge and 1 vertex (2 <= k - 1), keeps
ecc <= 2 and L_B <= k; so it suffices to prove the bound for the trimmed ball.

## 4. Theorem R: E2*(k) reduces to the case L_B(h) = k (proved)
Theorem R. If E2-RG+(k - 1) holds, then E2*(k) holds for every ball B with L_B(h) <= k - 1.
Proof. B has ecc(h) <= 2, girth >= 5, and L_B(h) <= k - 1, so E2-RG+(k - 1) gives
2e(B) <= (k - 2)(|B| - 1) <= (k - 1)(|B| - 1). QED.
Corollary R9. E2-RG+(8) is proved (e2_rgplus8_proof.md, refereed CORRECT). So E2*(9) holds at every heavy h of
the S9 minimal counterexample whose ball contains no induced rooted path on 9 vertices.
Remark. Theorem R gives slack (|B| - 1) in that case, so inductively E2*(k) for all k would follow from:
(i) E2-RG+(8) (proved) and (ii) for each k >= 9, E2*(k) in the case L_B(h) = k. Only (ii) is open.

## 5. The case L_B(h) = k (GAP, with what is proved)
Let P = h p x_0 .. x_{k-3} be an induced rooted path in B (so x_i in N2). Let z in N(h) - p be free (no neighbour
on P - h). By Lemma B (b) at least deg h - 1 - (k - 3) >= 2 neighbours of h are free.
Lemma K (contact lemma, proved; brute-force checked). Assume L(h) <= k (true in the S_k MC by M4, since deg h >= k).
For every child y of a free z:
 (K1) y is adjacent to some x_i (Lemma B (a); here P n N3 is empty), distinct children to distinct x_i;
 (K2) if x_i is the only neighbour of y on P, then 1 <= i <= k - 4.
Proof of K2. y is not adjacent to h, p (pi(y) = z), and z is free. If i = k - 3: h z y x_{k-3} x_{k-4} .. x_0 is
induced (y has no other neighbour on P; z, h none) with 3 + (k - 2) = k + 1 vertices: contradicts L(h) <= k.
If i = 0: h z y x_0 x_1 .. x_{k-3} is induced with k + 1 vertices: same contradiction. QED.
Consequences. Each free z has deg_G(z) - 1 <= k - 2 children, matched injectively into x_0 .. x_{k-3}; with
delta >= ceil(k/2) each free z has >= ceil(k/2) - 1 children on P. The new rooted paths h z y x_i .. (both
directions) have i + 4 and k + 1 - i vertices; they are again rooted paths in B, so the same lemma applies to
them, which generates a family of k-paths through every free z.
GAP. Turning this family into X <= (k - 3)(a + b) needs a discharging (vertices with s > k - 3 send charge along
the matched contacts) that has not been found. At k = 8 the analogous gap was closed by the specific Lemma C /
chain argument of e2_rgplus8_proof.md, not by a k-uniform rule. Lemma C_l (e2_rgplus9_partial.md) handles
s >= l - 2 for every l; the range k - 3 < s < k - 2 + (chain slack) is where every attempt stops.

Check of Lemma K: general/check_contact.py, 609 ball k-paths for K1, 49 single-contact cases for K2 at roots with
L(h) <= k, 0 failures. A first run that forgot the hypothesis L(h) <= k found 48 K2 failures (roots of small
degree, where single extension does not apply), so the hypothesis is necessary and the test has teeth.

## 6. What a full proof still needs
(ii) above, i.e. for each k >= 9: X <= (k - 3)(a + b) for trimmed balls of a P_{k+2}-free graph that contain an
induced rooted k-path. Lemma B, Lemma K and Lemma C_l are the available tools; none closes it.
