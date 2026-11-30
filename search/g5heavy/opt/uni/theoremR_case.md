# The exceptional case of Theorem R for all k: hand-proof attempt (2026-11-30, NOTES, NOT A PROOF)

Goal (e2_allk.md section 6, item (ii)): for every k >= 9, E2*(k) for trimmed balls B of a P_{k+2}-free graph with
deg h >= k that contain an induced rooted k-path. Here X = sum_{N2} s, and the target is X <= (k - 3)(a + b).
It suffices to prove the strong form E2S(k): X <= (k - 3) b. This is stronger, and could be false for some k.

## 1. The discharging lemma generalises to every k (short proof; it is the k = 9 proof with 6 replaced by k - 3)
Call w in N2 high if s(w) >= k - 2, low if s(w) <= k - 4. Lambda(w) = the low vertices at H-distance 2 from w.
Lemma D_k. Suppose, in a minimal counterexample to E2S(k):
 (A_k) every high w has |Lambda(w)| >= (k - 4)(s(w) - (k - 3));
 (B_k) no N2 vertex has two high H-neighbours.
Then X <= (k - 3) b.
Proof.
 * Give every v in N2 the charge s(v) - (k - 3). Every high w sends (s(w) - (k - 3)) / |Lambda(w)| <= 1/(k - 4)
   to each vertex of Lambda(w). High vertices end at 0, and vertices with s = k - 3 are not touched.
 * A low x receives only along x - y - w with y in S(x). Distinct y give distinct w (a repeat would be a C4), and by
   (B_k) each y has at most one high neighbour. So x receives at most s(x)/(k - 4).
 * x therefore ends at s(x) - (k - 3) + s(x)/(k - 4) = (s(x) - (k - 4)) (k - 3)/(k - 4) <= 0.
 * The total charge X - (k - 3) b is therefore <= 0. QED.
(This is a direct check of the algebra. The k = 9 instance is e2_k9.md, where 1/5 = 1/(k - 4).)

So the all-k problem reduces to the two LOCAL statements (A_k) and (B_k). These are about radius-2
neighbourhoods of one or two N2 vertices, with M1: every N2 vertex has s >= ceil((k - 2)/2), by minimality.

## 2. What the data says so far
 * k = 9: (B_9) is the R2 check. It is unresolved after 4 h with symmetry breaking. (A_9) was split into P1 to P3
   plus D7. The plain versions of S10 (an input to P1) are SAT, but they violate M1 one level out. The
   M1-strengthened S10gPd1 is rerunning with lazy triangles (opt/NOTES.md).
 * k = 7, 8: R2 analogues (opt/uni/gen_r2k.py) are running now. If (B_7) and (B_8) both come back UNSAT and
   certified, that is evidence that (B_k) is the right uniform statement. If either is SAT with a valid witness,
   then (B_k) is false as a local statement and the discharging needs a different shape (for example a high
   vertex sharing its gift between two high neighbours).

## 3. Toward a hand proof of (B_k) (idea, unchecked)
Setting: y in N2, high H-neighbours w1, w2, parents p1 != p2 (an H-edge joins different parents), py the parent
of y. Every one of the >= k - 3 further H-neighbours of w_i lies in N2. Two of them in S(w1) and S(w2) cannot be
adjacent unless no C4 is created (w1 y w2 is a path, so a common neighbour of w1 and w2 other than y would give a C4).
Consider the rooted paths h p1 w1 y w2 c, where c runs over S(w2) - y, then continue inside H.
 * L(h) <= k bounds each such continuation by k - 5 more vertices.
 * Lemma E bounds the s-value at their ends by |Q| - 3.
The hope is to show that two high hubs at distance 2 force a rooted path of k + 1 vertices, by threading
w1 -> y -> w2 and using the about (k - 3)^2 vertices of S(w1) and S(w2) to avoid blocking.
The blocking count in Lemma E is linear in the path length, while the pool of choices is quadratic in k. That is
the uniform-in-k mechanism to aim for. The risk is that blocking via the parents p1, p2 (children of the same parent
are pairwise non-adjacent, but may be adjacent to path vertices) eats the quadratic pool.

## 4. Toward (A_k) (idea, unchecked)
For high w: every u in S(w) has s(u) >= ceil((k - 2)/2) (M1). The sets S(u) - w are disjoint (C4), so
|V2(w)| >= s(w) (ceil((k - 2)/2) - 1). (A_k) asks for (k - 4)(s - k + 3) of them to be low. At s = k - 2 that is
k - 4 low vertices out of about (k - 2)(k - 4)/2, a small fraction, so the content is that NOT ALMOST ALL of V2(w)
can be non-low. The k = 9 checks D7 to D9 test exactly this. A uniform proof would show that a vertex v of V2(w)
with s(v) >= k - 3 blocks rooted extensions through w (Lemma K style), so that only boundedly many u in S(w) can
carry many non-low v's.

Status: section 1 is a proof (elementary, one paragraph). Sections 3 and 4 are directions only. Nothing about
(A_k) or (B_k) is proved for any k.
