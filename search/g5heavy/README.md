# G5 above average degree 6: the minimal-counterexample reduction (WOWII 133, girth 5)

Status labels: PAPER = argued on paper here, not yet independently re-read; DATA = checked by computer only;
OPEN = not proven.

## Statement S7
S7: every graph of girth >= 5 with average degree d > 6 has an induced path on 9 vertices.
S7 is exactly G5 for 6 < d <= 7 (the target there is an induced path on >= d + 2 vertices, i.e. on 9 vertices).

## Minimal counterexample (PAPER)
Let G be a counterexample to S7 with n minimal. Then:
- (M1) delta(G) >= 4. Deleting v of degree <= 3 keeps 2m' = 2m - 2deg(v) > 6n - 6 = 6(n - 1), keeps girth >= 5,
  and an induced path of G - v is induced in G. More generally any set X with e_inc(X) <= 3|X| is deletable.
- (M2) degree-4 vertices induce a forest: a cycle C of degree-4 vertices has e_inc(C) = 3|C|, deletable by (M1).
- (M3) every vertex h of degree >= 7 ("heavy"; one exists since d > 6) has L(h) <= 7, where L(h) is the largest
  number of vertices of an induced path starting at h. Proof: given an induced path h v2 .. v8, h has >= 6
  neighbours besides v2; v3 sees none of them (C4 through h, v2, v3), each of v4 .. v8 sees at most one (girth 5),
  so some neighbour w of h is free and w h v2 .. v8 is an induced 9-path.
- Hence (G, h) satisfies (H4) of k4_n4.md (girth >= 5, non-root degrees >= 4, L(h) <= 7), so by Theorem N4 and
  "N3 degree 4": ecc(h) <= 3, every N3(h) vertex has degree exactly 4, and G[N3(h)] is a forest whose components
  are trees of diameter <= 3 (lemma omicron, uses M2).
- (M4) every vertex of degree >= 5 is at distance <= 2 from every heavy vertex (N3 vertices have degree 4).

## Reduction (PAPER)
At a heavy root h, the bound from rgplus7_state.md reads 2m <= 6(n - 1) - 4|N1| - (4|N2| - sum s) + 2 c3.
If N3(h) is empty then E2S(7) strong gives 2m <= 6(n - 1) - 4|N1| < 6n, contradicting d > 6.
So:  S7 (= G5 for d <= 7)  <==  N3(h) = empty at some heavy vertex h of the S7 minimal counterexample
                            <==  c3 <= 2|N1| + (4|N2| - sum s)/2 at that h  (the RG+(7) tree-count bound,
                                 now only needed at heavy roots of a globally P9-free graph).
The new ingredient against RG+(7) at an arbitrary root: the whole graph is P9-free and h has degree >= 7, so
paths through h and paths avoiding h both kill configurations. Single-vertex rooted local analysis
(rgplus7_state.md, "consistent configurations") did not have this.

General form: G5 on (D - 1, D] <== the S_D minimal counterexample (delta >= ceil(D/2), P_{D+2}-free, heavy roots
with L <= D) has a heavy root where the RG+(D) count closes.

## Local test of N3(h) = empty (n3sat.py)
Leaf t of an N3 component (or an isolated N3 vertex) has up-neighbours x1, x2, x3 in N2 with distinct parents
p1, p2, p3 (C4 otherwise) and a 4th neighbour f. n3sat.py encodes a sound local relaxation (labelled vertices,
up to SLOTS extra neighbours for each designated vertex so its degree is >= 4, girth 5) and blocks induced
8-paths from h and induced 9-paths anywhere by CEGAR. UNSAT would prove N3(h) = empty and hence S7.
Results: see RESULTS below.

## RESULTS (12:06 CET, 2026-11-29)
- n3sat2.py 2 3 3 2 (SLOTS_X = 2, SLOTS_S = 3, SLOTS_F = 3, two siblings per p_i), blocking up to 40 paths per
  iteration: UNSAT after 1144 CEGAR iterations (8 s), 87,859 blocking paths. Also UNSAT with 3 siblings per p_i
  (2945 iterations) and with 10 paths per iteration (7391 iterations).
- Control: the same model with only the rooted condition (no 8-path from h; 9-paths elsewhere allowed, NO9=1) is
  SAT. So the global P9-freeness is what kills N3, as expected from rgplus7_state.md.
- Independent check: check_n3.py rebuilds the CNF from the model description with its own numbering and a
  totalizer cardinality encoding, checks each of the 87,859 blocking clauses is "this induced 8-path from h / this
  induced 9-path is absent", and Glucose4 returns UNSAT with a DRUP proof; drat-trim: s VERIFIED (447,822 clauses,
  4.9 s). Certificate: cert_main.json.gz.  Reproduce:
      python3 n3sat2.py 2 3 3 2 400000 0 3 40        (PATHS_OUT=cert.json to dump the paths)
      python3 check_n3.py cert.json out.cnf out.drup && drat-trim out.cnf out.drup

## Theorem S7 (G5 for average degree <= 7)
Every graph of girth >= 5 with average degree d in (6, 7] has an induced path on 9 >= d + 2 vertices.
Status: PAPER + verified SAT certificate. Dependencies: Theorem N4 and "every N3 vertex has degree 4"
(k4_n4.md, referee CORRECT in rgplus/REVIEW.md), E2-RG+(7) (referee CORRECT), and the soundness of the local
relaxation below (new, needs a re-read).
Proof. Let G be a minimal counterexample to S7 (M1)-(M3); G is connected (a component with average degree > 6
is a smaller counterexample). Let h be heavy. By (H4), Theorem N4 and "N3 degree 4", ecc(h) <= 3 and N3 vertices
have degree 4. If N3 is empty, E2-RG+(7) gives 2m <= 6(n - 1) < 6n, contradiction. Otherwise G[N3] is a forest by
(M2) (a shortest cycle among degree-4 vertices is induced, so e_inc = 3|C|), so some t in N3 has at most one N3
neighbour, hence >= 3 neighbours x1, x2, x3 in N2 (N4 empty); let f be a fourth neighbour. Parents p_i of x_i
are distinct (C4), p_i has >= 2 further children s_i1, s_i2 (degree >= 4, girth), and all of h, p_i, x_i, s_ij, t, f
are distinct (each coincidence gives a C3 or C4 or contradicts layers). Add, for each of x_i, s_ij, f in turn,
neighbours not yet chosen until it has 4 chosen neighbours; this needs at most 2, 3, 3 new vertices. The induced
subgraph on the chosen vertices satisfies every clause of the model (girth, degrees, t has exactly these 4
neighbours, x_i, f, t not adjacent to h) and, being induced, has no induced 9-path and no induced 8-path from h.
This contradicts the verified UNSAT. So N3 is empty, contradiction.  QED (modulo the dependencies).

So G5 now holds for every average degree <= 7 (RG+(<=6) for d <= 6, S7 for 6 < d <= 7).
Corollary: radius-2 graphs with low-degree centres and 6 < d <= 7 are covered (they are girth-5 graphs).

## locsat.py: general local relaxation tool (12:18 CET)
Spec files define labelled vertices, fixed edges and non-edges, exact neighbourhoods, minimum degrees and nested
slot trees (SLOTDEPTH); girth is enforced lazily (C3/C4 clauses added by CEGAR, each trivially valid).
- spec_s7_n3.py (re-encoding of the n3sat2 model): UNSAT, 1269 iterations. Control with no path bound: SAT.
- spec_s7_n4.py: S7 minimal counterexample, y at distance 4 from a heavy root (path h p x z y, y with a depth-3
  tree of degree->=4 neighbours, distance facts y's neighbours not adjacent to h, p; their neighbours not
  adjacent to h): UNSAT in 343 iterations (5 s). This is an independent computer re-proof of Theorem N4 in the
  S7 setting (P9-free globally), consistent with the referee-checked paper proof. Control: SAT.

## A simpler finish for S7, and the S8 reduction (PAPER, 12:28 CET)
Layer count. Let h be heavy in the S_D minimal counterexample (S_D: girth >= 5, 2m > (D - 1)n => induced P_{D+2}),
assume N4(h) is empty, and let B = {h} + N1 + N2. For t in N3 write u(t) = |N(t) & N2|, w(t) = |N(t) & N3|. Then
    2m = 2e(B) + sum_{t in N3} (2u(t) + w(t)).
G[B] is connected, ecc(h) <= 2 there, L_{G[B]}(h) <= L(h) <= D; trimming leaves only adds slack, so E2-RG+(D)
(known for D = 7, 8; referee CORRECT) gives 2e(B) <= (D - 1)(|B| - 1). Hence
    if every N3 vertex has deg(t) + u(t) <= D - 1, then 2m <= (D - 1)(n - 1), contradiction.
(The E2 proofs prove sum_{N2} s <= (D - 3)|N2|, so
2e(B) <= (D - 1)(|B| - 1) - (D - 3)|N1|; this slack is unused so far.)
- S7 (D = 7): N3 vertices have degree 4 (k4_n4.md), so the condition is u(t) <= 2, which is exactly the UNSAT
  lemma above (it allows any 4th neighbour f). So the forest step (M2) is not even needed.
- S8 (D = 8): S8 holds if, at a heavy root h (degree >= 8, L(h) <= 8 by single extension) of the S8 minimal
  counterexample (delta >= 4, P10-free), (i) N4(h) is empty and (ii) no N3 vertex has
  u >= 4, or u = 3 and deg >= 5, or u = 2 and deg >= 6, or u = 1 and deg >= 7.
  Each of (i), (ii) is a finite local question for locsat.py (spec_s8_*.py). Status: running.
For D >= 9 the method also needs E2-RG+(D), open for D = 9 (e2_rgplus9_partial.md).

## S8 case split, corrected (12:55 CET)
The violations of deg + u <= 7 are: (A) u >= 4; (B) u = 3, deg >= 5; (C) u = 2, deg >= 6; (D) u = 1, deg >= 7.
spec_s8_n3k3.py tested u >= 3 with deg >= 4, which includes the harmless case u = 3, deg = 4 (deg + u = 7); it is
superseded by spec_s8_u4.py (A) and spec_s8_u3.py (B). spec_s8_u2.py is (C), spec_s8_u1.py is (D),
spec_s8_n4.py is N4 empty. Symmetry images of blocking clauses (NIMG) are sound for any renaming because the model
forbids induced P10 among all its vertices.
Status 12:55: all five S8 runs unresolved after thousands of CEGAR rounds. Calibration: the same k=3 model with
P11 instead of P10 is also unresolved after 1500 rounds, so slow progress is not evidence either way.

## S8 local runs, 13:25 CET
- Memory: the full-size S8 runs grow to several GB of clauses (one OOM kill, two bad_alloc at a 3 GB cap) without a
  verdict after 10k-30k rounds: spec_s8_n4, u2, u3, a4, b5 all UNRESOLVED.
- Small relaxations (one sibling per parent, no extra root neighbours, leaf slots): spec_s8_a4_small.py and
  spec_s8_b5_small.py are SAT. The witnesses rely on degree-1 leaf slots, so this only says the radius is too
  small; it does not refute the lemmas. Depth-1 slot trees (spec_s8_*_d1.py, ~100 vertices) are running.

## Soundness fix (13:30 CET)
The first u = 1 / u = 2 specs labelled both the siblings s_ij of p_i and the up-neighbours y_j of t's N3
neighbours as distinct vertices. They can coincide (p_i s f_j t x_i is a 5-cycle, allowed), so those specs were
UNSOUND; no result from them is used. Fixed: siblings removed, p_i gets degree slots (depth 1) instead, so the
greedy choice may reuse an already chosen y_j. All labelled vertices in the other specs are provably distinct
(C3/C4 or layer arguments, see s7_proof.md section 3 and the spec headers).
S7 degree-free lemmas (to make S7 independent of "N3 degree 4"): spec_s7_u2.py (u = 2, deg >= 5) is UNSAT
(6784 rounds, fixed spec, certificate pending); spec_s7_u3.py, spec_s7_u1.py running.
- 13:35: spec_s7_u2.py certified: UNSAT (7146 rounds), check_loc.py UNSAT, drat-trim s VERIFIED (cert_s7_u2.json.gz).
  spec_s7_u1.py (u = 1, deg >= 6): UNSAT after 11239 rounds, certificate running.
- 13:50: spec_s7_u1.py: UNSAT (10008 rounds), check_loc.py independent encoding + Glucose4: UNSAT; drat-trim
  running (cert_s7_u1.json.gz). spec_s7_u3d5.py (u >= 3, deg >= 5) running. With N4 (certified) and the main
  certificate (u >= 3, deg 4) this would make S7 independent of k4_n4.md's "N3 degree 4" theorem.
- S8 runs: u2, u3, b5_d1 hit the memory cap (bad_alloc) unresolved; n4, u1, a4_d1 still unresolved.
- 14:15: spec_s7_u1.py certified: drat-trim s VERIFIED (813 s, 1,302,552 clauses). Remaining for a degree-free S7:
  spec_s7_u3d5.py (u >= 3, deg >= 5), three runs unresolved so far.
- S8: all runs ended unresolved (memory caps). L0-L4 OPEN.
- 14:40 final: S8 last attempt (spec_s8_a4 = L1 degree-4 case, 120k rounds; spec_s8_n4 = L0, 92k rounds; 3.5 GB
  caps, no images) unresolved. spec_s7_u3d5 (S7 u >= 3, deg >= 5) unresolved after 15k-20k rounds, solves now
  minutes each. S8 lemmas L0-L4 remain OPEN.

<!-- STATUS -->
## S8 status: verified vs solver-only (auto: status.py)

| lemma | statement | instance | solver | proof check |
|---|---|---|---|---|
| L0 | N4 empty | split: 60 cases (gen_n4t), 7 refined (gen_n4u); 96 leaves | 96/96 UNSAT | 96/96 drat-trim VERIFIED |
| L1 | no N3 vertex with u >= 4 | spec_s8_u4x (a4x: degree-4 subcase) | UNSAT | drat-trim VERIFIED |
| L2 | no N3 vertex, u = 3, deg >= 5 | spec_s8_u3x (b5x: degree-5 subcase, subsumed) | UNSAT (CaDiCaL on rebuilt CNF) | drat-trim VERIFIED |
| L3 | no N3 vertex, u = 2, deg >= 6 | spec_s8_u2y | UNSAT (CaDiCaL on rebuilt CNF) | lrat-check VERIFIED (CaDiCaL LRAT) |
| L4 | no N3 vertex, u = 1, deg >= 7 | split: 30 cases (gen_u1split; 6_p6 via deeper 6_p6_d) | 30/30 UNSAT | 30/30 drat-trim VERIFIED |

S8 (G5 for avgdeg <= 8), given s8_reduction.md: ALL LEMMAS proof-checked (drat-trim / lrat-check VERIFIED).
<!-- /STATUS -->

<!-- REPRO -->
## Reproducing the S8 certificates (run in search/g5heavy)

Tools: CaDiCaL 3.1.0 (github.com/arminbiere/cadical, commit e4d9bd9), drat-trim and lrat-check (github.com/marijnheule/drat-trim,
commit 2e3b2dc; `gcc -O2 -o lrat-check lrat-check.c`), python3 with python-sat 1.9.dev25. The solver runs (pathprop) only
produce the blocking-clause files `*.pblk`; packed in `certs/<lemma>_pblk.tar.xz` (unpack in this folder, see
certs/make_certs.py). The checkers below do not trust pathprop: they rebuild the CNF from the spec file (statement
re-encoded independently), re-derive every blocking clause from its vertex list alone (shape and length
checked; the clause says "this sequence is not an induced path / C4", valid in every model of the statement), and hand the CNF to a solver whose proof is checked.

| lemma | certificate | commands |
|---|---|---|
| L0 | 96 leaves, split/L0_leaves.txt; coverage `python3 audit_l0.py` | per leaf n: `NOSOLVE=1 python3 check2.py split/spec_$n.py split/spec_$n.pblk $n.cnf x`; `cadical --binary=false $n.cnf $n.drat`; `drat-trim $n.cnf $n.drat` (cert_leaf.sh; n4t_22_334 via cert_split.sh: `python3 check2.py ... $n.cnf $n.drup` with Glucose4 DRUP, then drat-trim) |
| L1 | spec_s8_u4x (and a4x) | `python3 check_loc2.py spec_s8_u4x.py blk/s8_u4x.pblk u4x.cnf u4x.drup`; `drat-trim u4x.cnf u4x.drup` (autocert.sh / by hand) |
| L2 | spec_s8_u3x | `NOSOLVE=1 python3 check_loc2.py spec_s8_u3x.py blk/s8_u3x.pblk u3x.cnf x`; `cadical --binary=false u3x.cnf u3x.drat`; `drat-trim u3x.cnf u3x.drat -t 40000` (cert_cadical.sh, ~7 GB) |
| L3 | spec_s8_u2y | `NOSOLVE=1 python3 check_loc2.py spec_s8_u2y.py blk/s8_u2y.pblk u2y.cnf x`; `cadical --lrat --binary=false u2y.cnf u2y.lrat`; `lrat-check u2y.cnf u2y.lrat` (cert_lrat.sh + lrat_finish.sh) |
| L4 | 30 split cases split/spec_u1s_* (6_p6 replaced by 6_p6_d; 6_p6 and 6_p6_dq are not leaves) | per case: `python3 check_loc2.py split/spec_$c.py split/spec_$c.pblk $c.cnf $c.drup`; `drat-trim $c.cnf $c.drup` (cert_split.sh) |

Exhaustiveness of the splits: L4 by gen_u1split.py (partitions of the six y_j by N1 parent, and whether p1 is one of the
parents); L0 by gen_n4t.py (distances of z's two and y's three further neighbours) and gen_n4u.py (N1 parents of the
a_i), checked by audit_l0.py. Logs: chk_s8_*.log, chk_s8_u2y.lrat.log, split/*.chk, split/*.chkc.
<!-- /REPRO -->

## Round "grind 8" (2026-11-29)
- pathprop.cpp: CaDiCaL + IPASIR-UP propagator (lazy C4 / induced-path clauses, every clause logged to .pblk;
  re-verified independently by check_loc2.py + Glucose4 DRUP + drat-trim). Up to 256 vertices (std::bitset).
- S7 degree-free: spec_s7_u3d5 (N3 vertex, u >= 3, deg >= 5) UNSAT, drat-trim VERIFIED (blk/s7_u3d5.pblk.gz).
  With the earlier certificates this removes the dependence of S7 on the "N3 degree 4" theorem (k4_n4.md).
  S7 still relies on E2-RG+(7).
- S8 lemmas on the depth-0 slot model: u1, a4, b5, u4 SAT. Models are trees whose slot leaves have degree 1;
  not genuine obstructions (leaves violate delta >= 4). Depth-0 local balls are too small for P10.
  Next: deeper slot trees (spec_s8_a4x, spec_s8_a4xs), model2.py parent chains.
- Depth-1 slots on the x's (spec_s8_a4x, spec_s8_u4x): pathprop UNSAT for both (L1, u >= 4).
  a4x: check_loc2 + Glucose4 DRUP + drat-trim s VERIFIED (blk/chk_s8_a4x.txt). u4x check in progress.
- 18:15 CET: b5x pathprop UNSAT (check running). Depth-0 n4 SAT: spurious (h has degree 1, slot leaves of degree 1-2);
  replaced by spec_s8_n4b (h degree >= 8, depth-1 slots on p, x, z). Running: u3x, n4b, u1y, u2y, u2yx.
- 18:30 CET: b5x checker hit MemoryError at the 4 GB cap (Glucose4 replay); deferred, since u3x (general L2) subsumes it.
- 18:56 CET: u4x (L1 general, u >= 4) drat-trim s VERIFIED (blk/chk_s8_u4x.txt): L1 CLOSED (SAT-verified, local lemma).
  u3x (L2) and u2y (L3) pathprop UNSAT; certificates being checked.
- 20:00 CET: b5x re-check (streaming checker): Glucose4 UNSAT, drat-trim running. u3x check running. n4b, u1y, u1yx (deeper L4 model) still solving.
- 20:40 CET: Glucose4 hits its int32 allocator limit on the u2y CNF; added cert_cadical.sh (independent CNF rebuild by check_loc2 NOSOLVE=1, standalone CaDiCaL DRAT, drat-trim).
- 21:13 CET: u2y, u3x certificates: CNFs rebuilt (12.7M / 14.6M clauses), standalone CaDiCaL solving (DRAT 3.8 / 2.6 GB so far). b5x drat-trim still running. n4b, u1y, u1yx unresolved.
- 21:45 CET: u1y (L4) timed out at 4 h, no answer. u2y drat-trim MEMOUT at 4.5 GB; rerunning with 9 GB. New L4 model spec_s8_u1yxf (depth-1 slots on x1, y's, f's).
- 22:02 CET: u3x (L2) independently rebuilt CNF (14.6M clauses) is UNSAT under standalone CaDiCaL; drat-trim on the 5 GB DRAT now running (7 GB cap). n4b (L0) timed out at 4 h, unresolved. Still running: u1yx, u1yxf (L4), u2y CaDiCaL re-solve (L3), b5x drat-trim.
- 22:10 CET: L4 case split (gen_u1split.py): 30 cases by the parents of y_1..y_6 in N1 (partition of 6 + whether p1 is a parent). Running 3 at a time with 2 h caps (run_split.sh).
- 22:30 CET: model2 parent chains made sound without UBALL (a chain element with r steps left is only required to
  have a parent at distances k <= r + 1; PARENTED dict for selected vertices). check2.py = check_loc2 + chain
  semantics re-encoded; end-to-end test (S7 n3 + chains) UNSAT, CaDiCaL DRAT, drat-trim VERIFIED; SAT control OK.
  L0 split (gen_n4split.py): 6 cases by the distances of z's two further neighbours, with parent chains. Running.
  drat-trim checks serialized (drat_queue.sh): u3x now, then u2y, then b5x.
- 22:40 CET: L4 split: 29 of 30 cases pathprop UNSAT within minutes (the y_j parents make h-rooted paths visible).
  Case 6_p6 (all six y_j adjacent to p1, so p1 has degree >= 8) SAT on the depth-0 model: a tree with degree-1
  leaves, not a genuine obstruction. Rerunning it with deeper slots (6_p6_d: x1, f's depth 1; 6_p6_dq: + q's).
  Split certificates checked one by one by cert_split.sh (check_loc2 / check2 + Glucose4 DRUP + drat-trim).
- 22:50 CET: L4 split: case 6_p6 UNSAT on the deeper model 6_p6_d (x1 and f's depth-1 slots). So all 30 L4 cases are
  pathprop UNSAT; 29 already drat-trim VERIFIED (split/*.chk), 6_p6_d being certified.
  L0: n4s_22 SAT, spurious (y's degree met by degree-2 leaves of x's slot tree). New split v2 (gen_n4t.py, 60 cases):
  y's three further neighbours labelled with degree >= 4 and depth-1 slots. Running 2 at a time, 2 h caps.
  Note: drat-trim prints "\rs VERIFIED"; scripts now grep '^.?s VERIFIED'.
- 23:20 CET: L0 split v2: 10 of the first 11 n4t cases UNSAT (all except 22_333, still running). u1yx (L4 unsplit) timed out; irrelevant now that the L4 split closed. 3 n4t workers with locking.
- 00:25 CET: L0: 28 of 31 started n4t cases UNSAT; the hard ones have all three v's at distance 3 (vc = 333). Refinement v3 (gen_n4u.py): label the v_i's N2 parents a_i (distinct by girth) and split on their N1 parents (partition + whether p), 7 subcases per 333 case, 35 total, running.
- 00:40 CET: all 35 v3 refinement cases UNSAT within minutes, so the five 333 cases are covered (44_333 was UNSAT directly). Remaining: the n4t cases not yet run (queue continues). Note: overwriting run_split.sh in place made running bash workers re-execute; workers restarted.
- 01:10 CET: L0: 24_334 and 33_334 closed by v3 refinement (8/8 UNSAT). 46 of 52 started n4t cases UNSAT directly; 7 cases covered by refinement.
- 02:05 CET: L4 6_p6_d drat-trim s VERIFIED (8832 s): L4 CLOSED, all 30 split cases drat-trim VERIFIED.
  L0 leaf certification switched to cert_leaf.sh (check2 NOSOLVE rebuild, standalone CaDiCaL DRAT, drat-trim; lock dir
  per case, 3 workers, 3 GB memory gate); leaf list split/L0_leaves.txt (96). Status table above via status.py.
- 02:25 CET: L0 leaves 95/96 drat-trim VERIFIED (cert_leaf.sh, CaDiCaL path; n4t_22_334 drat-trim on its Glucose DRUP
  still running). L3 u2y: second certificate path started (cert_lrat.sh: same independently rebuilt CNF, CaDiCaL
  --lrat, lrat-check from the drat-trim repo; tested on a leaf: VERIFIED, and a truncated proof gives NOT VERIFIED).
  u3x drat-trim (L2) still running. patterns.md refined (deg + u <= k - 1 fix, cost growth, route to general proof).
- 02:45 CET: L0 CLOSED: all 96 leaf cases drat-trim s VERIFIED (95 via cert_leaf.sh / CaDiCaL DRAT, split/*.chkc;
  n4t_22_334 via cert_split.sh / Glucose DRUP, split/spec_n4t_22_334.chk, 2908 s; its partial .chkc is a killed
  duplicate). Coverage: audit_l0.py (60 n4t cases, 7 refined into 43 n4u subcases, leaf list = split/L0_leaves.txt).
  Remaining proof checks: L2 u3x (drat-trim running; LRAT path queued after L3), L3 u2y (CaDiCaL LRAT solve running).
- 02:50 CET: L2 CLOSED: u3x drat-trim s VERIFIED (16745 s) on the independently rebuilt 14.6M-clause CNF
  (chk_s8_u3x.log). b5x (degree-5 subcase of L2) needs no separate certificate; its drat-trim was abandoned and
  /tmp files removed. drat_queue.sh stopped. L3 u2y: certificate via cert_lrat.sh (CaDiCaL LRAT + lrat-check) in
  progress; drat-trim on its DRAT proof is the fallback.
- 03:30 CET: L3 u2y: CaDiCaL LRAT solve finished (s UNSATISFIABLE, 7.6 GB LRAT); lrat-check running (lrat_finish.sh,
  retries with more memory, keeps files on failure). Added certs/ (all .pblk inputs, 46 MB xz) and the
  reproduction table above. split/L0_leaves.txt and audit_l0.txt were gitignored (*.txt); now force-added.
- 03:26 CET: L3 CLOSED: u2y LRAT proof (CaDiCaL --lrat on the independently rebuilt 12.7M-clause CNF) lrat-check
  c VERIFIED in 111 s (chk_s8_u2y.lrat.log). ALL FIVE S8 LOCAL LEMMAS L0-L4 NOW PROOF-CHECKED. S8 (G5 for average
  degree <= 8) follows given the PAPER reduction s8_reduction.md (E2-RG+(8) refereed, the reduction itself not yet)
  and the correctness of the spec encodings / checkers. Next: referee s8_reduction.md and the encodings.
