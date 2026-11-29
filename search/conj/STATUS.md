# WOWII 133 conjecture work after commit 55cf5ef (status at 12:05 CET, Nov 28 2026)

Nothing in this folder is committed. The only pushed Lean result is 55cf5ef (Girth5P8 plus the wording fixes).
Notation: G is connected and C4-free, path = number of vertices of a longest induced path, delta = min degree,
l = (2e - 3T)/n.
Conjectures: (D) delta >= 2, G != K3 => path >= 2 delta - 1. (D_r) path >= 2 rad + delta - 3.
(S) rad >= 2 => path >= 2 rad - 3 + l. (W) WOWII 133 itself: path >= rad + l.
New conjecture (A'): diam >= 4 and path <= 7 => l <= 3. This would settle case (A) (rad = 4, 3 < l <= 4) completely.

## Counterexample searches (chk.c / chk2.c, checked against gemini/tab10, tab12 rad/path/delta)
- All connected C4-free graphs, n = 15: 93,762,704 graphs, no violation of (D), (D_r), (S), (W). (A') also clean (chk2).
- n = 16: 1,201,732,437 graphs, no violation of (D), (D_r), (S), (W). (A') also clean (chk2).
- n = 17: still running (geng -cf 17 split 6 ways, started 10:43). Parts 3/6 and 4/6 are done:
  3,485,911,481 graphs, 0 violations. Parts 0, 1, 2 and 5 are unfinished. See err_n17_*.txt / out_n17_*.txt
  (a violator would be printed in out_n17_*).
- Random C4-free graphs, n = 15..60 (greedy, band and k-core variants, triangle-free and not): 400,000 graphs
  (seed 11), 0 violations of (D), (D_r), (S), (W). Batches with seeds 21 and 22 were stopped early, no result.
- Data for (A'): among C4-free graphs with diam >= 4 and path <= 7, the max l for n = 10..14 is 2.80, 2.73, 2.83,
  2.92, 2.86. No graph with l > 3 for n <= 16.

## Computer-proved lemmas (reveal-game case analysis, each checked by two independent programs)
Method: start from a geodesic, repeatedly reveal a new neighbour of a vertex below min degree. The adversary
picks every C4-free adjacency pattern of the new vertex to the revealed ones, while keeping revealed
dist(q0,q4) >= 4 (or exact distance labels). The prover wins when an induced path of the target length appears.
This is sound because the revealed graph is always an induced subgraph of G and every case is enumerated.
Programs: game_ord*.py (Python, unlabelled) and gamec*.c (C, nauty memo, distance labels).
1. (D) for delta = 4, triangles allowed: C4-free, delta >= 4 => induced P7. gamec: win at depth 9;
   game_ord.py: win at depth 9 (4,910 nodes).
2. Girth 5, delta >= 4 => induced P7 (reproduces Gemini's r6_g1b result). Both programs win at depth 9.
3. L2a: C4-free, delta >= 3, dist(q0,q4) = 4, q0 in no triangle => induced P8. game_ord2.py (ENDTF=2,
   depth 6, 101 nodes, tree in strat_q0_notri.txt) and gamec4 (ENDTF=2, depth 6).
4. L2b (stronger): same, but only assuming that every triangle through q0 contains q1 => induced P8.
   game_ord3.py (ENDTF=4, depth 7, 383 nodes, tree in strat_q0_tri_only_q1.txt) and gamec4 (ENDTF=4, depth 6).
   Corollary: in a C4-free graph with delta >= 3 and rad >= 4, if some vertex lies in no triangle, then
   path >= 8. So case (A) with delta >= 3 is open only when every endpoint of every distance-4 geodesic has a
   triangle avoiding its geodesic neighbour, which in particular means every vertex lies in a triangle.
   These are not in Lean yet: they are finite case trees (123 and 737 lines) that could be turned into Lean
   like Girth5P8.

## Still open
- (A), triangles allowed, delta >= 3. The plain game does not close it: no win up to depth 10 with labels and
  the dist-5 lemma (g3_tri_d10.txt, 5.6e9 nodes), and no win up to depth 9 with the "triangle at each end
  avoiding the geodesic" rule (gamec5, RULE=1). Gemini r8_g4 shows the blocking configuration: every outside
  neighbour of the end triangles hangs on q2, so everything is within distance 2 of q2. The missing ingredient
  is to also use rad >= 4 at q2, i.e. a second geodesic from q2. That needs a multi-centre game.
- (A) with a vertex of degree <= 2, (D) for delta >= 5 (girth 5, delta 5 => P9: no win up to depth 9, 3.9e8
  nodes; the depth-10 run was stopped), (D_r) and (S) in general, and all of l > 4.
- Cheap-set deletion for (A): the reduction works for (A') (deleting D keeps C4-free and path <= 7, keeps
  diam >= 4 if G - D stays connected and keeps a far pair, and does not lower l when 2e(D) - 3T(D) <= 3|D|).
  So a minimum counterexample to (A') has no cheap deletable set, e.g. no leaf and no non-cut vertex with
  2 deg - 3 t <= 3. Turning that into a proof needs a P8 certificate search like the P7 one. Not started.

## Refuted
Nothing new refuted. Earlier dead ends still stand (gemini/SUMMARY.md).

## Gemini spend (gemini/cost.log)
- Since 55cf5ef: r7_g3 $0.4645 (low thinking, but all 30,000 output tokens went into thinking, so the answer
  was empty) and r8_g4 $0.2116 (low thinking, max output 14,000, gave a useful partial analysis).
- Total: measured from usage metadata $6.8987, plus $7.2876 for dropped or unknown calls counted at
  worst case, so $14.1863 conservative of the $20 cap ($5.81 left).

## Lean formalization of result 3 (DONE, builds, standard axioms only)
- Generator: search/endtri/gen_endtri.py (uses game_ord3 ENDTF=4 strategy, depth 7) writes the case tree:
  77 reveals, 292 P8 leaves, 865 C4 closures, 44 triangle closures, 222 distance closures (7,085 lines).
- Lean file: fc/OpenMath/EndTriP8.lean = search/endtri/head.lean + body7.lean + tail.lean.
  Theorems: eight_le_path_of_endTri, eight_le_path_of_q0_noTri, eight_le_path_of_noTri_vertex,
  eight_le_path_of_rad4_noTri, conjecture133_rad4_of_noTri_vertex.
- Compile: `cd fc && lake env lean OpenMath/EndTriP8.lean`, about 70 s, only propext / Classical.choice /
  Quot.sound. WOWII133Summary got conjecture133_minDeg3_noTriVertex_of_l_le_four, the floor version, and
  new umbrella disjuncts.
- n = 17 update: 4 of 6 parts done, 10,047,807,138 graphs, 0 violations; parts 1/6 and 5/6 still running.

## All-triangle case, multi-centre game (started 12:20 CET)
search/allTri/gameK.py: centres q0, q4, q2 and r (dist(q2, r) = 4), every vertex labelled with its 4 distances.
Rules: degree >= 3, parents, all distances <= 4 (dist-5 lemma), L2 at every distance-4 pair (EndTriP8), every
vertex in a triangle (EndTriP8 corollary + rad >= 4). FIRST RESULT: all 25 initial label patterns are won at
depth 4 (841k nodes, 19 s). If confirmed, C4-free + min degree >= 3 + rad >= 4 => induced P8 (case (A) for
min degree >= 3). Cross-check and Lean certificate pending.
- n = 17 FINISHED: all 6 parts, 17,992,683,043 connected C4-free graphs, 0 violations of (D), (D_r), (S), (W).
- All-triangle game update (12:35): the triangle rules are not even needed. With only degree >= 3, parent
  moves and all distances <= 4, gameK.py (NO_H3=1 NO_H4=1) wins all 25 initial states at depth 4. The independent
  brute-force checker search/allTri/check2.py (own C4 test, own label enumeration, no shared code) is
  confirming state by state (running, check2_d4.txt). Greedy strategy tree: 7,433 reveals, 39,388 P8 leaves,
  too large for a direct Lean certificate; working on a smaller strategy.
- Greedy smaller strategy (search/allTri/greedy.py): 883 reveals, 2,487 P8 leaves at depth 4. Plan: Lean
  certificate split into one lemma per initial label state (25), labels as `G.dist c v = k` facts.

## 2026-11-28 13:20 CET: radius-4, min degree 3 Lean certificate (building)
- Box rebooted once at about 12:45 CET (a 4-way parallel build of 13 MB files ran out of memory); some
  files were lost and recreated. Lesson: one Lean file per <= 300 KB, at most 3 builds at once.
- lean/OpenMath/RadFourBase.lean (exists_parent, lip, pos, tri): builds.
- search/allTri/gen_rad4.py: one lemma per strategy node (memoised), gen_split.py: chains of files
  RadFourC{idx}P{p}.lean (<= 300 KB) + RadFourC{idx}.lean (theorem case_{idx}), 25 cases.
- search/allTri/gen_main.py + main_tail.lean: RadFourP8.lean with eight_le_path_of_labels (dispatcher),
  eight_le_path_of_rad4, conjecture133_rad4_minDeg3. Dispatcher compiles against stubbed cases.
- Builds run in background: search/allTri/lean/build_chain.sh via xargs -P 3, log build_status.txt.
  Cases 0 and 1 built OK (no errors).
- n = 17 parts 1 and 5: finished earlier (see above), 0 violations; total 17,992,683,043 graphs.
- 13:25 CET: pushed 964ad11 (sources only, WIP). Background build still running (cases 0, 1, 3 OK, no
  failures so far; gen_split.py still generating cases 14 to 24). To resume: when build_status.txt shows
  "case N OK" for all 25, copy search/allTri/lean/RadFourP8.lean and RadFourBase.lean into lean/OpenMath
  (plus gen/*.lean), build RadFourP8, check axioms, then add to verify.sh, Summary, README, NOTES.
  If any case fails: build_status.txt says "case N FAILED at file", look at log_<file>.txt.
- 13:10 CET: 6 of 25 cases built, no failures; generator at case 20; check2 rerun on the 6 unconfirmed cases in background (check2_d4b.txt). Summary update staged in search/allTri/stage/.
- 13:14 CET: 71 of 205 files built (9 cases complete), no failures; 4 build workers; check2 rerun: 3 of 6 remaining states True so far.
- 13:18 CET: independent checker (check2.py) confirms the remaining 6 states: all 25 initial states True at depth 4 (check2_d4.txt + check2_d4b.txt). Lean: 118 of 205 files built, cases 0-11, 13, 14 complete, no failures.
- 13:25 CET: 24 of 25 cases built, case 21 finishing; files copied into lean/OpenMath (not committed yet).
- 13:29 CET: all 205 files built; RadFourP8 builds, axioms propext/Classical.choice/Quot.sound only.
- 13:29 CET: Summary rebuilt with conjecture133_minDeg3_of_l_le_four and floor version (standard axioms). Docs, verify.sh, radfour_order.txt, axioms_output.txt updated. Committing.
- 13:30 CET: pushed 57d580b + 3e59eb0. Open within l <= 4: rad 4, 3 < l <= 4 with a vertex of degree <= 2. l > 4 open.

## 2026-11-28 13:40 CET: the last l <= 4 gap (rad 4, 3 < l <= 4, a vertex of degree <= 2): exploration only
- Box reboot had removed nauty; reinstalled (apt nauty 2.8.9).
- Min degree cannot simply be relaxed in the game: C8 is C4-free with rad 4, min degree 2 and no induced P8
  (l = 2), so any proof must use l > 3 (an average), not a local degree rule. gameK with MINDEG=2 (new env var)
  and NO_H3=NO_H4=1 leaves 15 of 25 initial states unsolved at depth 4, as expected (and its distance cap 4
  is not even justified without min degree 3).
- New data (search/conj/chk3.c): connected C4-free graphs with rad >= 4 and no induced P8:
  n = 9..11: none; n = 12: 1; n = 13: 3; n = 14: 20; n = 15: 93. Every one has a vertex of degree <= 2
  (in fact many leaves), and max l is 2.000 (n = 12..15). Some have a vertex with a(v) = deg - t >= 4
  (up to 6), so "every vertex has a(v) <= 3" is false; the bound must be an average.
- Conjecture (R): C4-free, rad >= 4, no induced P8 => l <= 2 (true for n <= 15). l <= 3 would close the gap.
- Gemini r9_g5 ($0.1957, low thinking): proposes discharging, charge a(v) - 3, leaves and pendant-triangle
  vertices absorb 2 from their neighbours, then heavy vertices send to sinks within distance 2. Its three local
  lemmas are only sketched (Lemma 1: two heavy vertices at distance 3 give P8) and not checked. Next step:
  test those lemmas by computer, then make them reveal-game lemmas.
- Gemini total: $14.3820 conservative ($5.62 left).

## 2026-11-28 13:50 CET: discharging lemmas tested on all rad >= 4, P8-free, C4-free graphs (exploration)
- chk4.c (= chk3.c that prints every graph of the class with ALL=1). Class sizes (connected, C4-free,
  rad >= 4, no induced P8): n = 8: 1 (C8), 9..11: 0, 12: 1, 13: 3, 14: 20, 15: 93, 16: 380
  (n = 16: all 1,201,732,437 C4-free connected graphs scanned, 6 parts, a few minutes each).
- Conjecture (R) l <= 2 still holds through n = 16 (max l = 2.000; C8 and others attain 2).
- search/conj/lemtest.py on all 497 graphs with 12 <= n <= 16: after Rule 1 of r9_g5 (leaves take 2 from their
  neighbour, degree-2 vertices in a triangle take 1 from each neighbour) NO vertex has positive charge
  (max ch1 = 0). So Gemini's Lemmas 1 to 3 hold, but only because they are vacuous: Rule 2 is never needed.
- Stronger local statement found, true for every graph in the data: for every vertex v, the neighbours u of
  v with a(u) >= 2 contain at most 2 pairwise non-adjacent ones. Call (K_m): "C4-free, rad >= 4, no induced
  P8 => no vertex has m pairwise non-adjacent neighbours with a >= 2". Data: (K_3) holds for n <= 16.
- (K_4) implies l <= 3 for the class, which closes the last l <= 4 gap: with I a maximum independent set of
  N(v), a(v) <= alpha(N_{a>=2}(v)) + L(v) + P(v) (L = leaf neighbours, P = pendant-triangle neighbours), so
  ch1(v) = a(v) - 3 - 2L(v) - P(v) <= 0 for a(v) >= 2, ch1 = 0 for a = 1, and sum ch1 = sum (a - 3) <= 0.
- (K_4) is not local in v alone: the spider with legs 2, 2, 2, 2, 4 is C4-free, P8-free, ecc(v) = 4, and v has
  4 such neighbours (but rad = 3). So the case analysis must use rad >= 4 at a second vertex.
- search/lowdeg/gameH.py (centres v, x) cannot win for that reason. search/lowdeg/gameH4.py (centres v, x,
  p = neighbour of v towards x, y = far vertex from p) has 69,235 initial label states; Python is too slow
  (random sample of 100: 86 unsolved at depth 3). Needs a C port and probably more centres. Not done.
- No Gemini spend this chunk (total $14.38 conservative, $5.62 left).
- 13:48 CET: gameH4 random sample of 100 initial states (NU = 4): all solved by depth 6 (2.67M nodes).
  Full run started in background: 6 shards (SHARD=i/6, NU=4, max depth 7), logs search/lowdeg/shard_nu4_*.log.
  If all 69,235 states close, (K_4) is computer-proved (pending an independent check), which with the
  discharging count above gives l <= 3 for the class, i.e. the last l <= 4 gap. Nothing in Lean yet.
- Gemini r10_g6 ($0.2111, low thinking, asked for a hand proof of (K_4)): all 14,000 output tokens went into
  thinking, empty answer. Total now $14.5931 conservative ($5.41 left); this chunk $0.2111.
- 13:48 CET: fixed a soundness gap in gameH4 initial states (x = y and x ~ y were missing); 73,424 initial states; shards relaunched.
- 13:51 CET: full Python run is too slow (about 300M nodes per shard, hours) and its memo would not fit in memory; shards stopped. Needs a C port (like gamec*.c). Running a fixed-version random sample of 300 states (25 min cap), log search/lowdeg/sample300_nu4_fixed.log.
- 13:58 CET: fixed-version sample of 300 random initial states: 291 closed by depth 4, the other 9 still being searched at depth 5 (process capped at 25 minutes). (K_4) is NOT proved; it needs a full run, preferably in C, plus an independent check, then Lean.

## 2026-11-28 14:05 CET: C port of gameH4 (search/lowdeg/gameH4c.c)
- dump_init.py writes the 73,424 fixed initial states (init_nu4.txt). gameH4c.c: same game, full-key memo.
- Agrees with gameH4.py on the first 40 states (same win depths). First 300 states at depth 6: 284 won, 16 open.
- Full run: 7 shards (A 7 7), max depth 7, results res_nu4_*.txt (one line per state: WIN d / OPEN).
- 14:10 CET result: the 4-centre game CANNOT settle (K_4). search/conj/chk5.c finds connected C4-free graphs
  with no induced P8 that satisfy every gameH4 hypothesis (v with 4 independent neighbours of a >= 2,
  ecc(v) >= 4, p a neighbour of v towards a farthest vertex with ecc(p) >= 4) but have rad 3: 0 at n <= 11,
  848 at n = 12..14 (h4real.txt). So some start states are genuinely unwinnable. Full run stopped after 2,980
  states: 2,939 WIN (depth <= 7), 41 OPEN at depth 7 (res_nu4_partial.txt).
- In those graphs the vertices of eccentricity <= 3 are some u_i (distance 1 from v) and/or vertices at
  distance 2 or 3 from v. Next design: a game with dynamic centres ("far move": for a revealed vertex z near
  v, add a centre y_z with d(z, y_z) >= 4 and label every revealed vertex), or choose v / the u_i more cleverly.
- Independent checker search/lowdeg/chkH4.c (adjacency matrices, brute-force neighbour subsets with a direct
  C4 test, brute-force label vectors with direct consistency tests, moves in index order, separate memo):
  confirms every WIN it was given: first 300 states 284/284, partial run 2,939/2,939 OK, 0 FAIL.
- Lean: nothing new, since (K_4) is not settled. The counting step ((K_4) => l <= 3) is written out above
  but not formalised.
- Gemini: no call this chunk (total $14.5931 conservative, $5.41 left).

## 2026-11-28 14:15 CET: dynamic far centres (search/lowdeg/gameH6c.c)
- Far move: at a revealed vertex z within distance 2 of v (used once per z), add a centre y with
  d(z, y) = f in 4..6 (y new, adjacent only to revealed vertices at revealed distance >= f-1 from z, or an
  existing vertex at revealed distance >= f). Old vertices get unknown labels to y; parent/a2 moves need all
  revealed neighbours' labels known. With FAR=0 it reproduces gameH4c (first 40 states identical).
- Running on the 41 open states (init_open41.txt), 6 shards, depth <= 7.
- Regression set: regress848.py turns each of the 848 rad-3 graphs from chk5 into a start state realised
  inside the graph (reg848.txt). Soundness check of the old rules (FAR=0, depth 6): 369 of 848 run so far,
  0 WIN, as required (run continues in background, reg_old.txt).
- With far moves the search is much heavier (old labels to a new centre are unknown, so new vertices branch
  over up to 5 values per new coordinate): the first regression graph (K??CA?_cBoPk, v = vertex 10, its
  eccentricity-3 vertex 11 is at distance 2 from v) is still OPEN at depth 5 (171M nodes, 36 s); depth 6
  was started with a 15-minute cap (reg1_far_d6.txt). On the 41 open states no state finished at depth <= 7
  in about 10 minutes x 6 shards; stopped.
- Conclusion for this chunk: the far-move rule is implemented and sound-by-construction, but it does not win
  at feasible depths. A contradiction from a fake far vertex needs the far move plus a whole geodesic back
  (about 4 to 6 more moves). Better next designs: make z a centre as well (labels to z known), or prove a
  separate lemma "a vertex at distance <= 2 from v with ecc >= 4 forces structure X" and use X directly.
- (K_4) NOT settled; no Lean; no Gemini this chunk (total $14.5931 conservative, $5.41 left).

## 2026-11-28 14:25 CET: z-as-centre design (search/lowdeg/gameZc.c)
- Far move at z (within distance 2 of v): z becomes a centre, every revealed vertex gets its exact distance
  to z (all consistent values enumerated), then unless some revealed vertex is already at distance >= 4 from
  z, a new vertex y with d(z, y) = 4 is added with full labels. All labels stay known. FAR=0 reproduces gameH4c.
- First regression graph (rad 3): WIN at depth 4 (286k nodes), was OPEN at depth 5 with gameH6c.
- Running: all 848 regression states and the 41 open states, 3 shards each, depth <= 7.
- CORRECTION 14:30 CET: the first gameZc build skipped the case where y has no revealed neighbour (S empty).
  That made it unsound: it "won" 1500 of 1500 soundness states taken from real rad >= 4, P8-free graphs
  (search/lowdeg/regressNU.py, NU = 2, 8,592 states from the 497 sel*.txt graphs; NU = 3 gives none,
  consistent with (K_3)). The WIN results above (848 regression, 41 open) are void and were deleted.
- Fixed gameZc (S empty allowed): soundness sample of 50 real-graph states all OPEN at depth 5 (good).
  First regression graph: OPEN at depth 4 (6.7M nodes), depth 5 not finished within 7 minutes.
  So the z-as-centre game does not win the first regression graph inside the 15-minute budget.
- Structure check on the 894 (graph, v) pairs of h4real.txt (rad-3 graphs carrying the (K_4) configuration
  at a vertex v with ecc(v) >= 4): the nearest vertex with ecc <= 3 is at distance 1 from v in 694 pairs and
  distance 2 in 200, never further. So far moves at distance <= 2 are the right kind of move, but the
  contradiction needs a z-centre plus a length-4 geodesic out of z (about 5 more reveals) on top of the
  start, i.e. depth >= 6 to 8, which this search cannot reach.
- Conclusion: (K_4) is NOT proven. Next idea needed: a separate structural lemma (for example: in a C4-free,
  P8-free graph, a vertex v with 4 independent neighbours of a >= 2 has a vertex at distance <= 2 with
  ecc <= 3), proved by its own search that starts from the z-geodesic instead of discovering it.

## 2026-11-28 14:55 CET: near-centre lemma search (search/lowdeg/genL.py, gameL.c)
- Lemma (NC): C4-free, P8-free, v with 4 pairwise non-adjacent nbrs u1..u4 each with a >= 2 => some vertex
  within distance 2 of v has ecc <= 3. Data (h4real, 1027 configs): a witness always lies in U or N(U).
- Search: z = u1, geodesic z,g1..g4 (y = g4) pre-placed, centres v, z, y; genL.py gives 711 start states
  (g1 may be v, g2 may be some u_j). gameL = gameZc + far moves restricted to U and N(U), tried first.
- Soundness (genL.py real mode, NU = 2, 5,964 states from 497 real rad >= 4 P8-free graphs; 600 sampled):
  FAR=0 600/600 OPEN at depth 4, FAR=1 600/600 OPEN at depth 4.
- FAR=0, depth <= 5: 351 of 711 won, 360 open. Running FAR=1 depth <= 4 on the 360.
- FAR=1 on the 360: no state finished at depth 4 within ~5 minutes per shard. Single-state timing (first open
  state): depth 2 0.3 s, depth 3 41 s and 63M nodes, still open; depth 4 extrapolates to about an hour per
  state. Killed. The cost is the far move itself (every revealed vertex's distance to the new centre is
  enumerated, then a new y with full label vectors).
- Not verified independently (chkH4 handles only the 4-centre, no-far format), so even the 351 FAR=0 wins
  are search results only, not claims.
- Status: lemma (NC) NOT proven. 351/711 lemma start states close without any far move; the other 360 need
  a second eccentricity argument (a second z), which this search cannot reach. Exploration only.

## 2026-11-28 15:05 CET: shrink-the-far-move attempt (exploration, nothing proven)
- Shape mining (h4real, 1027 setups, n <= 14): vertices z within distance 2 of v with ecc(z) >= 4 have small
  degree (z in N(U): deg <= 3 always; z in U: deg <= 4, mostly deg 2). In real rad >= 4 P8-free graphs
  (497 graphs, NU = 2 setups) U-vertices reach degree 7, so the bound is tied to the 4-setup, not to
  ecc >= 4 alone.
- Hand facts (proved, easy): with geodesic v,x1..x4 (ecc(v) >= 4), at least 2 of the ui are "good"
  (ui != x1, ui not adjacent to x1). For good i and any nbr w of ui outside N[v]: w is not x1, x2, x4 and not
  adjacent to x1 or x4, so (w, ui, v, x1, x2, x3, x4) is an induced P7 unless w ~ x2 or w ~ x3. C4-free then
  gives at most one such w per neighbour of {x2, x3}. This is only a P7, not a contradiction, so it does
  not by itself shrink the far move.
- Conditional test (gameLd.c, DEGCAP=1 = the UNPROVEN degree bound deg(U) <= 4, deg(N(U)\{v}) <= 3, as a rule):
  on the 360 open lemma starts, depth <= 6, no far moves: 123 win (depth <= 2), 237 still open. Real-graph
  soundness sample (600, depth 5): all open. So even the unproven degree rule leaves 2/3 of the open cases.
- One Gemini consult (low thinking, 14k cap): $0.21, ran out of tokens in thinking, empty answer; its
  thoughts reached the same induced-P7 observation only. Gemini total now $14.80 of $20.
- Assessment: three search designs (far move with unknowns, z-as-centre, pre-placed geodesic) and one shape
  rule all stall. Recommendation: write up the l <= 4 gap as open with conjecture (R)/(K_4) and the data,
  rather than spend more compute.

## 2026-11-28 17:00 CET: new-idea chunk ("finish the conjecture")
VERIFIED (Lean, standard axioms only: propext, Classical.choice, Quot.sound; no sorry):
- lean/OpenMath/K4Reduction.lean: `sum_indepNeighborsCard_le_three_mul`, `l_le_three_of_K4`,
  `conjecture133_of_K4`. Any C4-free graph with (K4) (no vertex with 4 pairwise non-adjacent neighbours that
  are not "clique-like", i.e. each has a(u) >= 2) has sum_v a(v) <= 3n, so l <= 3, so WOWII 133 holds (any
  radius). Discharging: clique-like u has deg <= 2 and a(u) <= 1; a(v) <= 3 + #(clique-like nbrs of v).
  So the last l <= 4 gap is now formally reduced to ONE lemma: (K4) for C4-free, rad = 4, P8-free graphs.
NOT PROVEN (data / ideas only):
- Data (all 497 class graphs, n <= 16, C8 excluded): exactly ONE 2-connected block that is not an edge or a
  triangle; it is a 6-cycle with 0..4 triangles glued on its edges (blocks C6, X7_8, X8_10, X9_12, X10_14);
  diameter is always 5; cycle rank c = T + 1 (T = #triangles). Identity for C4-free graphs:
  sum_v a(v) = 2m - 3T, so l = 2 + (2c' - T - 2)/n with c' = c - T; the data c' = 1 gives l <= 2 (conj. R).
- Literature: Auger (EJC 2008) Lemma 4 / Theorem 1: a centre with no centre neighbour gives an induced path
  on 2 rad + 1 = 9 vertices, so in the gap every centre has a centre neighbour (not formalised here).
- Hand idea (unfinished): with geodesic v x1..x4 and y far from x1 (ecc(x1) >= 4, d(v,y) = 3, geodesic
  v z1 z2 y), the path x4 x3 x2 x1 v z1 z2 y is an induced P8 unless z2 ~ x3 or y ~ x4; this is where the
  hexagon v x1 x2 x3 z2 z1 of the data comes from. A full classification along these lines would prove (K4)
  and (R), but it is a long case analysis and was not completed.
- Gemini k4b ($0.272, thinking budget ignored, empty answer). Total now $15.08, $4.92 left.

## 2026-11-28 17:10 CET: hand-proof chunk for (K4) (no Gemini, no game searches)
VERIFIED in Lean (lean/OpenMath/TwoGeodesics.lean; axioms propext, Classical.choice, Quot.sound; no sorry).
G connected, C4-free; distances from v; "good" neighbour u = u != x1 and u not adjacent to x1.
- `eight_le_path_of_geodesics_43`: shortest paths v p1..p4 and v q1 q2 q3, p1 != q1, p1 !~ q1, none of
  p2q2, p2q3, p3q2, p3q3, p4q3 => induced P8. (The hexagon step: one of these 5 edges must exist.)
- `eight_le_path_of_geodesics_52`: shortest paths v p1..p5 and v q1 q2, p1 != q1, p1 !~ q1, p2 !~ q2,
  p3 !~ q2 => induced P8.
- `eight_le_path_of_far_tri`: v p1..p5 shortest, u, u' distinct non-adjacent nbrs of v other than p1,
  w ~ u, d(v,w) = 2, w ~ p2, w !~ p3 => induced P8 (p5 p4 p3 p2 w u v u').
- `eight_le_path_of_ecc6`: v p1..p6 shortest, u, u' distinct non-adjacent nbrs of v other than p1,
  u good, w ~ u with d(v,w) = 2 => induced P8.
HAND (easy, not in Lean): in a (K4) configuration u1..u4 at v at most one ui equals x1 and at most one is
adjacent to x1 (v, x1 have <= 1 common neighbour), so >= 2 ui are good. With the lemmas above:
- (K4) at v forces ecc(v) in {4, 5}.
- ecc(v) = 5: every second neighbour w of v through a good ui is adjacent to x3 (52 + far_tri), so each
  good ui has exactly one neighbour at distance 2 from v (C4), v ui w x3 x2 x1 is an induced 6-cycle, the
  P7 uj v ui wi x3 x4 x5 cannot be extended, and every vertex at distance 5 from v has degree <= 2.
REMAINING (NOT PROVEN):
- ecc(v) = 5 sub-case. Data (165 K4 configs at ecc-5 vertices in the 848 radius-3 regression graphs): the
  vertex of eccentricity <= 3 is always a second neighbour w that lies on a shortest path to a distance-5
  vertex, i.e. one ui equals x1 and w = x2. Missing lemma: "(K4) at v, ecc(v) = 5, ui = x1 => ecc(x2) <= 3",
  plus the case with >= 3 good neighbours (all their w's adjacent to x3).
- ecc(v) = 4 sub-case: only the hexagon step (geodesics_43) is proven; data: the low-eccentricity vertex is
  ui itself (most configs) or at distance 2-3. Fully open.

## 2026-11-28 17:20 CET: ecc(v) >= 5 case of (K4) CLOSED in Lean
VERIFIED (lean/OpenMath/K4Ecc5.lean, `false_of_K4_ecc_ge_five`; axioms propext, Classical.choice,
Quot.sound; no sorry; about 7 s). Hypotheses: G connected, C4-free, path G < 8 (no induced P8), every vertex
has a vertex at distance >= 4 (rad >= 4), I = >= 4 pairwise non-adjacent non-clique-like neighbours of v,
some y with d(v,y) >= 5. Conclusion: False. This supersedes the "ecc(v) = 5 sub-case" item above.
Proof (each step a Lean lemma):
- `card_good`: >= 3 members of I are good for x1 (so the "x1 in U" and ">= 3 good" cases are one case).
- `exists_far_nbr`: a non-clique-like neighbour u of v has a neighbour w at distance 2 from v.
- ecc 6: `eight_le_path_of_ecc6`. ecc 5: `adj_x3`: every such w of a good u is adjacent to x3.
- `x1_nbr_eq`: x2 is the only neighbour of x1 at distance 2 (else s x1 v u w x3 x4 x5 for two good u).
- `dist_x2_le_L2/L3/L4`: every vertex at distance 2, 3, 4 from v is within 3 of x2. Tools: geodesics_52,
  geodesics_43, and the induced paths y q p v u w x3 x4, y r q x3 w u v u', y r q p v u w x3, choosing u
  among the >= 3 good ones to avoid at most 2 C4-forced exclusions (`exists_avoid`, `hasW_unique`).
- layer 5: two members of I good for both shortest paths force their w's to be adjacent to both third
  vertices, so (C4) every shortest path to a distance-5 vertex passes x3, hence within 3 of x2.
- so ecc(x2) <= 3, contradicting rad >= 4. Data check before formalizing: ecc(x2) <= 3 held in all 987
  (geodesic, K4-config) pairs at ecc-5 vertices of the 848 regression graphs (both x1 in U and not).
REMAINING (NOT PROVEN): (K4) at a vertex v of eccentricity exactly 4, i.e. at a centre (rad = 4).
Step-2 findings (exploration, nothing proven):
- The ecc-4 case cannot be done by P8-freeness alone: the spider (v with four legs u_i w_i and one leg
  x1 x2 x3 y) is a tree, P8-free (longest induced path 7), has (K4) failing at v with ecc(v) = 4, and its
  only low vertex is x1 (rad 3). So rad >= 4 has to be used at a vertex near v, not only at x2-type vertices.
- Data (846 (v, K4-config) pairs at ecc-4 vertices in the regression graphs): a vertex of ecc <= 3 always
  lies in layer 1 or 2, but there is no single canonical one: in 15 configs no low vertex lies on shortest
  paths to all distance-4 vertices; in 82 the only canonical ones are in U (layer 1).
- "Every distance-4 vertex has a shortest path starting in U" held on that data but is false in general
  (spider), so it is not a usable lemma.
Possible routes (untried): a discharging variant of K4Reduction that tolerates (K4) failures at centres
(the rad-4 P8-free class has l <= 2 on all data, so there is slack); or a two-centre argument using a centre
neighbour of v (Auger, not formalized).

## 2026-11-28 17:27 CET: ecc(v) = 4 (centre) case, serious attempt, NOT closed (exploration only)
Nothing new proven in Lean in this chunk. Findings:
- Correction to the plan "show sum alpha(N(v)) <= 4n": that is not enough. In the gap (rad 4, 3 < l <= 4) an
  induced P8 already gives path >= 8 >= 4 + l, so the only open graphs are P8-free, where path = 7 (Chung) and
  133 needs l <= 3, i.e. sum alpha(N(v)) <= 3n. A discharging variant must reach 3n.
- Auger's centre-neighbour fact holds on all 497 class graphs (every centre has a centre neighbour). Hand
  attempt: if no neighbour of v is a centre, each neighbour a has a vertex at distance 5, giving geodesics
  v a1..a4 and v b1..b4 with b1 not in N[a1] and only chords a_i b_(i-1) allowed; the symmetric condition
  needed to kill those chords is not available, so this route did not give the induced P9. NOT PROVEN.
- Hand (not in Lean, easy from geodesics_43): if y is at distance 4 via x1 and z has d(x1,z) >= 4 with
  d(v,z) = 3 (geodesic v p q z), then x3 ~ q or y ~ z, and v x1 x2 x3 q z resp. v x1 x2 x3 y z is an induced
  path of 6 vertices starting at v. Any good leg u - w at v with w missing all of its last 4 vertices gives an
  induced P8 (w u v + that path). The case d(v,z) = 4 gives two far vertices and only the P9 chord pattern.
- Data on the class (497 graphs, n <= 16): ecc-4 vertices have at most 2 pairwise non-adjacent
  non-clique-like neighbours, ecc-5 vertices at most 1. So (K4) holds there with a lot of room.
- Data on the 846 (v, K4-config) pairs at ecc-4 vertices of the regression graphs: the legs u_i - w_i do NOT
  have to attach to one common vertex even when every u_i has ecc >= 4 (18 of 41 such configs), and the
  vertex of ecc <= 3 is either a neighbour of v or a w_i, with no single canonical choice. This is why the
  ecc-5 layer argument does not transfer directly.
REMAINING (NOT PROVEN): (K4) at a centre v (ecc(v) = 4 = rad) of a connected C4-free P8-free graph.

## 2026-11-28 18:00 CET: centre case, far vertex of x1 (Lean, partial)
VERIFIED (lean/OpenMath/K4Ecc4.lean; axioms propext, Classical.choice, Quot.sound; no sorry). Checked on its
own; not yet in verify.sh (the full verify.sh run started 17:22 was left untouched; add K4Ecc4 after it ends).
Setting: connected, C4-free, path G < 8, shortest path v x1 x2 x3 y (d(v,y) = 4), z with d(x1,z) >= 4.
- `adj_or_adj_of_far_x1_three`: d(v,z) = 3, shortest path v p q z => x3 ~ q or y ~ z.
- `eight_le_path_of_hex_leg`: x3 ~ q, leg u (good for x1, u != p), w ~ u at distance 2, w missing x2, x3, q, z
  => induced P8 w u v x1 x2 x3 q z.
- `eight_le_path_of_oct_leg`: y ~ z, leg u good for x1, w missing x2, x3, z => induced P8 w u v x1 x2 x3 y z.
- `chords_of_far_x1_four`: d(v,z) = 4, shortest path v p q r z => x2~q or x3~q or x3~r or (x1~p and (y~r or y~z)).
  (Exhaustive check of all 64 chord sets on these 9 vertices: 14 survive C4/P8, all covered by this disjunction.)
REMAINING (NOT PROVEN): the legs may attach to the long path (w adjacent to x2, x3, q or z), and the
distance-4 chord patterns are not closed; the centre case of (K4) stays open.

## 2026-11-28 18:15 CET: centre case, Gemini hints checked in Lean (K4Ecc4.lean)
Gemini (gemini-4-neon, thinking level low) proposed these; each is now VERIFIED in Lean (standard axioms, no sorry):
- `adj_x3_q_of_far_x1_three`: the octagon case is impossible; with any u ~ v, u != x1, u !~ x1, u != p the far
  vertex z at distance 3 forces x3 ~ q (else u v x1 x2 x3 y z q is an induced P8). So d(v,z) = 3 means an
  induced hexagon v x1 x2 x3 q p with z ~ q.
- `leg_attach_of_hex`: in that hexagon case every L2-neighbour w of a leg u good for x1 and p is adjacent to
  x3, q or z (w ~ x2 alone gives u' v u w x2 x3 q z).
- `chords_of_far_x1_four'`: d(v,z) = 4 with a leg u good for p (u != x1) forces x2 ~ q, x3 ~ q or x3 ~ r.
REMAINING (NOT PROVEN): hexagon case with every good leg attached to {x3, q, z}; distance-4 case with
x2~q, x3~q or x3~r. Gemini also sketched restrictions from ecc(q) >= 4 (not yet checked).
UNVERIFIED Gemini sketch (e4c, not checked in Lean or data; hint only): using ecc(q) >= 4 (q the L2 vertex
of the hexagon) it claims to rule out a far vertex s of q with d(v,s) = 3, and leaves exactly:
(R1) d(v,s) = 2 via a ~ x1, a !~ p, with a specific good-leg configuration;
(R2) d(v,s) = 4 via v p b c s with b ~ x2, b !~ x3, q, z, c !~ x2, x3, q, z;
(R3) distance-4 case with x2 ~ q, x1 !~ p, x3 !~ r, good legs attached to {x2, q, r};
(R4) distance-4 case with x3 ~ r, x2 !~ q, good legs attached to {x2, x3, r}.
These would be the next things to check in Lean.

## 2026-11-28 18:35 CET: centre case CLOSED; WOWII 133 for all l <= 4 (Lean)
VERIFIED in Lean (axioms propext, Classical.choice, Quot.sound; no sorry), each file checked on its own with
`lake env lean`; not yet in verify.sh (the verify.sh run started 17:22 is still going; add K4Ecc4, K4Centre and
WOWII133L4All after it ends).
- lean/OpenMath/K4Centre.lean (Gemini e4d outline R1-R4, every step formalised; one simplification: in R3.3
  the sub-case b ~ r with a = x1 is impossible directly since x1 b r z would have length 3):
  - `hex_false`: d(v,z) = 3 (hexagon v x1 x2 x3 q p, z ~ q). s far from q, d(v,s) in {2,3,4}; every branch is an
    induced P8, or two good legs with w ~ x3 and w ~ q (C4).
  - `x2q_false`: distance-4 case with x2 ~ q, s far from x2.
  - `x3r_false`: distance-4 case with x3 ~ r, s far from x2; the last branch (a = x1) applies
    `x2q_or_x3r` to v x1 b c s and then `x2q_false`.
  - `false_of_K4_ecc_four`: (K4) cannot fail at an ecc-4 centre.
  - `k4Prop_of_ecc_ge_four`: (K4) for connected C4-free P8-free graphs with every eccentricity >= 4
    (with `false_of_K4_ecc_ge_five`).
  - `conjecture133_of_radius_four_l_le_four`: WOWII 133 for rad = 4, l <= 4, every minimum degree.
- lean/OpenMath/WOWII133L4All.lean: `conjecture133_of_l_le_four_all`, WOWII 133 for every connected graph
  with l <= 4 (rad = 4 from K4Centre, rad != 4 from P7TMain).
- Data check of R1-R4: not run separately. The regression configs are not C4-free P8-free graphs with all
  eccentricities >= 4, so they cannot exercise the far-vertex steps; the full Lean proof replaces that check.
The e4c sketch above is superseded. Still OPEN: WOWII 133 for l > 4 (with l > rad - 1).

## 2026-11-28 19:10 CET: start on l > 4 (data + one Lean lemma)

Note: the upstream form uses floor(l), so the band 4 < l < 5 (target path >= rad + 4) is not covered by
`conjecture133_of_l_le_four_all` and is still open.

PROVEN (Lean, `lean/OpenMath/GreedyPath.lean`, standard axioms):
- `common_card_le_one`: in a C4-free graph two distinct vertices have at most 1 common neighbour.
- `succ_le_path_of_minDegree`: C4-free, min degree d >= 3 implies an induced path on >= d + 1 vertices
  (greedy extension: the end of an induced path p1..pm has at most m - 2 blocked neighbours).
- `conjecture133_of_radius_add_l_le_minDegree_add_one`: real-form 133 when rad + l <= minDegree + 1.

DATA (search/lbig, `lip` = exact longest induced path, `path=N+` means a lower bound):
| graph | n | rad | l | path | slack |
|---|---|---|---|---|---|
| Petersen | 10 | 2 | 3 | 5 | 0 |
| Heawood | 14 | 3 | 3 | 7 | 1 |
| Hoffman-Singleton | 50 | 2 | 7 | >= 20 | >= 11 |
| ER_5 polarity | 31 | 2 | 3.87 | 15 | 9.1 |
| ER_7 polarity | 57 | 2 | 4.91 | >= 24 | >= 17 |
| ER_11 / ER_13 | | 2 | 6.95 / 7.96 | >= 40 | large |
| PG(2,q) incidence q=3,5,7,11 | | 3 | 4, 6, 8, 12 | 11, 26, >=40, >=40 | large |
| SA (girth-5 start), n=30/40/48 | | 3 | 4.33 / 4.83 / 4.98 | >= 12 (capped) | >= 4 |
| SA (old run, l recomputed), n=48/56/64 | | 3 | 5.25 / 5.64 / 5.9 | 26 / 30 / >= 35 | >= 17 |
- Exhaustive: max l over C4-free connected graphs with n <= 16 is 3.5, so l > 4 needs n of about 25+;
  no exhaustive data exists for l > 4. Every l > 4 graph found has slack >= 4.

UNPROVEN, tested only:
- (RD) C4-free, min degree >= 3 implies path >= rad + minDegree. 0 violations for all connected C4-free graphs with
  min degree >= 3, n <= 16 (n=13: 503, n=14: 6059, n=15: 91433, n=16: 1655659 graphs); min slack 0 (Petersen).
  (RD) would give 133 for every graph with l <= minDegree, in particular all regular C4-free graphs.
- Generalised (K_t): no vertex with t independent neighbours u having a(u) >= 2 implies l <= t - 1 (the K4Reduction
  discharging argument generalises on paper; NOT formalised).
- The local form "(K_{path-rad+1})" is FALSE in general: spider (centre v, legs v-u_i-w_i, k >= 4) has rad 2,
  path 5, and v has k independent non-cliquelike neighbours; 133 still holds there (l about 2). So a general
  reduction must be weighted (discharging), not local.

Literature: DeLaVina WOWII lists 133 as open. H. Chen, "Partial Results on the WOWII-133 Graffiti Conjecture"
(Zenodo 10.5281/zenodo.22054834, AI-generated, not checked): floor(l) <= 2, minimal counterexample with floor(l)=3
has rad >= 4. K_{s,s}-free min degree d gives induced paths of length d^{1/2s}/2s (JGT); C4-free greedy gives d + 1.

Most promising route: prove (RD) (geodesic from a centre plus greedy extension at the far end), then handle
irregular graphs (l > minDegree) with weighted discharging generalising K4Reduction.

## 2026-11-28 19:35 CET: toward (RD), geodesic + greedy (Lean) and data

Convention check: `path` counts VERTICES (Lean: `8 ≤ path G` means an induced P8). Petersen: rad 2, delta 3,
path 5 = rad + delta, so (RD) is tight there.

PROVEN (Lean, `lean/OpenMath/GreedyPath.lean`, standard axioms, no sorry):
- `extend_near`: greedy step where only a chosen set N of path vertices can block the end.
- `geo_step`, `geo_greedy`: extend a geodesic y..x at y greedily. Invariant after a steps: the end is within
  distance a of y and position t is at distance >= t - a from y, so only positions 3..2a+2 can block; degree
  >= 2a+3 lets the path grow.
- `dist_add_le_path`: C4-free, connected, min degree >= d, dist(y,x) = D >= 2, 2a+1 <= d gives an induced path on
  D + 1 + a vertices, i.e. path >= D + ceil(d/2).
- `radius_add_le_path`: path >= rad + ceil(delta/2) when rad >= 2.
- `conjecture133_of_l_le_half_minDegree`: real-form 133 when rad >= 2 and l <= ceil(delta/2).
So 133 is now proven whenever l <= max(rad - 1, delta + 1 - rad, ceil(delta/2)) (last one needs rad >= 2).

DATA (search/rd/cand.c, gh.c; all connected C4-free graphs with delta >= 3):
- (A) path >= diam + delta (stronger than (RD)): 0 violations for n <= 15 (n=15: 91433 graphs).
- The bound D + ceil(delta/2) for ARBITRARY greedy choices from ANY geodesic is tight (min slack 0, n <= 14), so the
  plain greedy argument cannot reach (RD); the extension must be chosen.
- Anchoring at a centre fails: for some centres x, no geodesic to a farthest vertex extends to rad + delta
  (8 graphs at n=14, 46 at n=15). But for every graph SOME vertex x, some farthest y and some extension work
  (0 failures n <= 15).
- Two-ended greedy gives path >= D + delta - 1 once D is about delta + 2 or more (paper argument, not in Lean), but
  in that regime Chung already covers l <= delta - 1, so it adds nothing for 133.

UNPROVEN: (RD) path >= rad + delta and (A) path >= diam + delta. The hard regime is rad <= delta (small diameter).
Weighted K_t generalisation: not started (it was conditional on (RD) closing).
Gemini: one call (rd1, low thinking) hit the output limit with no answer, cost $0.24 (total $17.57).

## 2026-11-28 20:05 CET: (A) path >= diam + delta, rule mining and two-phase greedy (Lean)

PROVEN (Lean, `GreedyPath.lean`, standard axioms, no sorry):
- `geo_step2`, `geo_greedy2`, `greedy_prefix`: greedy extension where the distance invariant only holds on a prefix.
- `minDegree_add_le_path`: C4-free, connected, min degree >= d, dist(y,x) = D with 2 <= D <= d gives
  path >= d + ceil(D/2). (Grow the geodesic at x to d + 1 vertices, then at y; idea from Gemini rd2, checked.)
- `minDegree_add_half_radius_le_path`: path >= d + ceil(rad/2) when 2 <= rad <= d (centre + farthest vertex).
- `conjecture133_of_l_le_minDegree_sub_half_radius`: real-form 133 when 2 <= rad <= delta and l <= delta - floor(rad/2).
Coverage of 133 so far: l <= max(rad - 1, ceil(delta/2) [rad >= 2], delta - floor(rad/2) [2 <= rad <= delta]),
plus everything with l <= 4.

PAPER ONLY (not in Lean, checked by hand): stuck-end lemma |P| >= deg(e) + 1 + #{v in P : dist(e,v) >= 3};
two-ended greedy gives path >= D + delta - 1 when D >= delta, and path >= delta + 2 when D = 3.

DATA (search/rd/rule.c, two.c, twoall.c, twow.c, worst.c, best64.c, samp.c, rmc4.py):
- Rule that works on all data: for EVERY diametral pair (x,y) there is SOME x-y geodesic and a TWO-ended extension
  reaching D + delta (0 failures, all C4-free delta >= 3 graphs n <= 15). Fails if "some geodesic" is replaced by
  "every geodesic" (37 graphs at n=14), or if only one end may be extended (54 at n=14). One-ended works for SOME
  diametral pair (0 failures n <= 14). "Prefer the neighbour farthest from x" does not work as a uniform rule.
- Worst case of two-ended greedy from a diametral geodesic: D + delta - 1 (n <= 13, delta = 3).
- Random maximal C4-free graphs, n = 64, delta 4-5: worst-case one-ended greedy reaches only D + delta - 2 (tight with
  the proven D + ceil(delta/2) at delta = 5), but the best extension of every sampled diametral pair reaches D + delta.
- Algebraic graphs (ER_q, Hoffman-Singleton, PG(2,q) incidence): even worst-case greedy reaches D + delta.

UNPROVEN: (A) and (RD). Open regime: 3 <= D <= delta, where greedy loses up to about D/2 (two-ended) or delta/2 (one-ended).
Gemini: rd2 (low thinking, 40k cap) answered, $0.39; total $17.96.

## 2026-11-28 22:00 CET: statement audit, and path >= delta + 2 (Lean)

STATEMENT AUDIT (original source vs Lean):
- Original, DeLaVina, Written on the Wall II, conjecture 133 (http://cms.dt.uh.edu/faculty/delavinae/research/wowII/,
  live site returns HTTP 500; read from the Wayback copy of wowII/all.html and wowIIdefs.js), status "O" (open),
  dated July 12, 2005:
  "If G is a simple connected graph, then path(G) ≥ rad(G)+ [average of λ(v)]^χC4"
  Definitions linked from it: path(G) "The number of vertices of a largest induced path of the graph."; rad(G)
  "The minimum of eccentricities of vertices of the graph."; λ(v) "The independence number of the subgraph induced
  by the neighbors of vertex v."; χC4(G) "is 1 if G is C4-free (not necessarily induced) and 0 otherwise."
- Lean (upstream FormalConjectures/WrittenOnTheWallII/GraphConjecture133.lean, both at our pin 9097e2f and at
  current main): `(rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ)` with `l G` = real average of `indepNum` of the induced
  neighbourhood, `path` = vertices of a largest induced path, `rad = G.radius.toNat`, `hasC4` = 4 distinct vertices
  with a 4-cycle of edges (not necessarily induced), `G.Connected`.
- Result: NO mismatch. The only extra hypothesis is `[Nontrivial α]` (n >= 2); the one-vertex graph satisfies the
  original trivially (path 1 >= 0 + 0), so nothing is lost.
- The floor: upstream had `⌊l G⌋` between PR #4282 (2026-06-17) and PR #5727 (2026-09-13, "drop the floor on l G").
  Current upstream and our main theorems use the REAL l. So there is no separate "floor band": our
  `conjecture133_of_l_le_four_all` is the real form for l <= 4, and everything with l > 4 (including 4 < l < 5) is
  simply the open case. The `*_floor_*` theorems only concern the obsolete floor statement (weaker, implied by the
  real form); nothing needs re-stating.

PROVEN (Lean, `GreedyPath.lean`, standard axioms, no sorry):
- `end_key`, `end_surj`, `end_uniq`: if no induced path has more than m vertices and e p q ... is induced on m
  vertices with deg e >= m - 1, adjacency is a bijection between N(e) \ {p} and {p} ∪ (positions >= 4).
- `add_two_le_path`: C4-free, min degree d >= 3 gives path >= d + 2 (exchange argument; idea from Gemini rd3,
  checked line by line and formalised). Tight for Petersen. Improves `succ_le_path_of_minDegree` by one.
- `conjecture133_of_radius_add_l_le_minDegree_add_two`: real-form 133 when rad + l <= delta + 2.
Gemini: rd3 $0.19; total $18.16.

## 2026-11-28 21:55 CET: average / weighted direction for l > 4

DATA (search/avg/avg.c, all connected C4-free graphs n = 6..13, 932,260 at n = 13; and girth >= 5 graphs,
`geng -ctf`, n <= 15, 2,045,279 at n = 15). d = average degree, l as in 133.
- C4-free, n <= 13: E1 path >= rad + d FAILS (slack -0.77); E3 path >= d + 1 FAILS; E4 path >= l + 2 FAILS
  (-0.85); E5 path >= 2l - 1 HOLDS (min slack 0 at n = 10); E6 path >= rad + degeneracy HOLDS (min slack 0).
- Girth >= 5 (there l = d exactly), n <= 15: E1 = 133 holds (min slack 0 at n = 10, 0.133 at n = 15),
  E3 path >= d + 1 holds, E5 path >= 2d - 1 holds, E6 holds (slack >= 1 for n >= 12).
- E5 + Chung (path >= 2 rad - 1) would give 133 except when |rad - l| < 1. E5 and E6 are UNPROVEN.

COVERAGE of the proven Lean bounds on larger graphs (search/avg/cov.py; graphs in search/avg/graphs (git-ignored; regenerate with search/rd/rmc4.py n seed tri and from search/lbig/sa_l4.log) and
search/lbig): covered: Petersen, Heawood, Hoffman-Singleton, ER_q (q = 5,7,11,13). NOT covered by anything
proven: inc_q (q = 5,7,11; rad 3, l = delta), random maximal C4-free graphs (n = 64, 120; rad 3, l 4.5..7.7),
and all SA l > 4 graphs (rad 3, l 5.25..5.91). In all of these l > delta and often l > degeneracy
(triangle-free random n = 120: delta 5, degeneracy 6, l 7.7), so min-degree or core arguments cannot reach them:
the typical hard case is rad = 3 with l close to the AVERAGE degree.

PROVEN (Lean, `GreedyPath.lean`, standard axioms, no sorry):
- `path_induce_le`: path of an induced subgraph <= path G.
- `add_two_le_path_of_core`: C4-free, nonempty s with every vertex of s having >= d >= 3 neighbours in s gives
  path >= d + 2 (so path >= degeneracy + 2 when degeneracy >= 3). Generalises `add_two_le_path` to irregular
  graphs.
- `conjecture133_of_radius_add_l_le_core_add_two`: real-form 133 when rad + l <= d + 2 for such a core.

GEMINI av1 ($0.48, low thinking): asked for path >= d + c with d the AVERAGE degree in girth >= 5. No general
proof. Useful points (not formalised): the d/2-core peeling gives path >= floor(d/2) + 3, and the barrier is that
(a,b)-biregular graphs have d close to 2a while every subgraph has min degree <= a; a min-degree bound
path >= 2 delta - c would give path > d - c via the core. It claims a proof of path >= d + 1 for (a,b)-biregular
girth >= 5 graphs (NOT checked). Total Gemini spend $18.64.

OPEN: 133 for l > 4 in general. Most promising unproven route: path >= 2 delta - 1 in girth >= 5 (or E5), plus
an analogue with rad.

## 2026-11-28 22:20 CET: literature + data for path >= 2 delta - 1 and the rad version (no new Lean)

LITERATURE:
- Aravind, Cambie, Cames van Batenburg, de Joannis de Verclos, Kang, Patel, "Structure and colour in triangle-free
  graphs", EJC 28(2) (2021) P2.47, arXiv:1912.13328. Lemma 16: girth >= 5 and min degree d >= 2 gives d! induced
  paths on d + 2 vertices from every vertex (our `add_two_le_path` is the same bound, also allowing triangles,
  C4-free only). Lemma 13: K_{2,t}-free, min degree d gives an induced cycle of length >= 2 + ceil((d-1)/(t-1)).
  Theorem 14: girth >= 16k+5 gives induced cycles of length >= 3 + d(d-1)^k. They remark that for girth 5 an
  induced cycle of length Omega(d^{3/2}) is only "conceivable" (best possible by ER polarity graphs).
- Nothing found proving path >= 2 delta - c (or anything beyond delta + O(1)) for induced paths in girth >= 5
  graphs in terms of the minimum degree. So path >= 2 delta - 1 looks OPEN, not a known lemma to cite.
- Related but not usable here: K_{s,s}-free min degree d gives an induced path of length d^{1/(2s)}/(2s)
  (J. Graph Theory, doi 10.1002/jgt.70040); induced linear forests in regular graphs (arXiv:1911.02332).

DATA (all UNPROVEN conjectures, holding on everything tested):
- path >= 2 delta - 1 (girth >= 5): Petersen tight (5); Robertson graph (only girth-5, delta >= 4 graph on 19
  vertices) has path 11 vs 7; Hoffman-Singleton 20 vs 13; random girth-5 graphs n = 60..200 (delta 4..7) and
  long "ring" girth-5 graphs (rad 4..6, delta 3..5) all pass with large slack. Exhaustive girth-5 graphs n <= 15
  have delta <= 3, so they only test delta = 3.
- Two-degree girth >= 5 graphs, path >= d + 1 (Gemini av1 claim): holds for all girth-5 graphs n <= 15
  (E3 above, which includes all two-degree ones), subdivided K_m (m = 4..10), Steiner triple system incidence
  graphs STS(7), STS(15), STS(31), random two-degree girth-5 graphs. Claim itself not checked as a proof.
- rad versions on all connected C4-free graphs n <= 14 (8,596,844 at n = 14; search/avg/rad.c, logs rad_n13.log,
  rad_n14.log): R1 path >= 2 rad + delta - 3 HOLDS (min slack 0, delta <= 2 cases; >= 1 when delta >= 3);
  R2 path >= 2 rad + degeneracy - 3 HOLDS; R3 path >= 2 rad + l - 3 HOLDS (this is (S)); R4 path >= 2 rad when
  delta >= 3 HOLDS; diam + rad + delta - 3 FAILS. Small graphs with delta >= 3 have rad <= 3, so the ring graphs
  were added: all reach 2 rad + delta - 3, and also 133 itself (rad 4..5 with l 6.2..7.5: path >= 11, 12, 13).
- Why R1 matters: with Chung (path >= 2 rad - 1), R1 for delta >= 4 gives path >= 2 rad + 1, which covers every
  l < rad + 1, i.e. the near-diagonal |rad - l| < 1 case when delta >= 4.

GEMINI g2d ($0.22, low thinking): asked for path >= 2 delta - 1 in girth >= 5. It could not prove it, nor even
delta + 3 for delta >= 4; it reproved delta + 2 (Lemma 16) and showed that in a tight case (path = delta + 2) the
end vertex has degree exactly delta and its pending neighbours biject onto p4..pm, with local rerouting
giving no contradiction. Total Gemini spend $18.85 (cap $19.50); no further calls planned.

LEAN: nothing new this chunk. R1 would need Chung's induction (on induced subgraphs, which changes min degree)
combined with the end-greedy, which does not compose directly.

## 2026-11-28 22:30 CET: R1 attempt (overnight chunk, no Gemini)

PROVEN (Lean, `GreedyPath.lean`, standard axioms, no sorry; one light compile):
- `exists_dist_eq_of_le`: every distance up to dist(y, x) is realised from y (along a geodesic).
- `diam_add_le_path`: C4-free, min degree >= d, diam >= 2, 2a + 1 <= d gives path >= diam + 1 + a
  (= diam + ceil(d/2)).
- `minDegree_add_half_diam_le_path`: path >= d + 1 + b for 2b + 1 <= D, D = any value in [2, min(diam, d)].
- `conjecture133_of_radius_add_l_le_diam_add_half_minDegree`: 133 when rad + l <= diam + ceil(delta/2).
- `conjecture133_of_radius_add_l_le_minDegree_add_half_diam`: 133 when rad + l <= delta + ceil(min(diam,delta)/2).
These strictly extend the rad-based versions (diam >= rad), but on the test graphs (search/avg/cov.py, new
columns) they only cover graphs that l <= 4 or Chung already covered. No hard graph is newly covered.

R1 (path >= 2 rad + delta - 3), R4 (path >= 2 rad, delta >= 3): NOT proven. What failed and why:
- Chung's 2 rad - 1 path (our `chung_aux`/`lemma4`) is built in an induced subgraph H (farthest vertices
  deleted, so min degree is not inherited). Its end y is the unique vertex of H at distance rad from the centre
  c', so every other neighbour of y is at distance rad - 1 from c' and may touch the S-part of the path. The
  other end z is farthest from S_2, so it has no "outward" neighbour either. So neither end has a neighbour that
  is guaranteed non-adjacent to the interior, and the end-greedy / end_key exchange cannot be attached.
- Two-ended geodesic + BFS layers (from u, extend at both ends of a u-v geodesic): a vertex in layer t can have
  many neighbours in layer t - 1 in a C4-free graph (only those sharing a parent are excluded), so staying in
  outer layers can lose almost all of the degree; and a farthest end has no outward neighbours at all.
- Even if R1 were proven it would NOT cover the hard rad-3 graphs: at rad 3, R1 says path >= delta + 3,
  which covers 133 only when l <= delta (e.g. inc_q, regular). The random/SA rad-3 graphs have l well above
  delta (t120: delta 5, l 7.7). For them 133 IS path >= l + 3, which no min-degree bound can give.

UNFORMALISED SKETCH (girth >= 5, delta >= 3; checked by hand only): if path = delta + 2 then for a longest
induced path p1..pm (m = delta + 2) the delta - 1 outside neighbours of p1 have distinct first neighbours, which
must be exactly p4..pm (triangle/C4 exclusions), so deg p1 = delta and some x is adjacent to p1 and pm only:
C = p1..pm x is an induced cycle of length delta + 3. Every vertex adjacent to C then has exactly 2 neighbours
on C (one would give an induced path on delta + 3 vertices), at C-distance >= 3, every vertex of C has degree
exactly delta, and every pair of C-vertices at C-distance >= 3 has exactly one common neighbour off C
(Petersen fits: k = 6). Getting a contradiction from rad >= 3 was not reached.

REMAINING: the core open case is rad = 3 with l > delta, i.e. path >= l + 3 for C4-free graphs of radius 3.

## 2026-11-28 22:45 CET: rad 3 core case, average-based (overnight, no Gemini)

TESTED (search/lrad/lrad.c, all connected C4-free graphs n = 10, 12, 13, 14; 8,596,844 at n = 14; logs
lrad_n*.log; min over graphs, split by radius):
- path - l: rad 1 >= 1.14, rad 2 >= 2.14, rad 3 >= 3.43, rad 4 >= 5.0, rad 5 >= 7.57 (133 holds everywhere).
- path - avgdeg: rad 1 >= 0.23, rad 2 >= 1.23, rad 3 >= 3.000 (TIGHT, n = 14, degrees 2^9 4^4 8, path 6),
  rad 4 >= 4.71, rad 5 >= 7.43. So the data supports (K) "rad >= 3 implies path >= rad + avgdeg", which
  would give 133 for every rad >= 3 (l <= avgdeg). (K) fails for rad 1 and 2 (E1 above). UNPROVEN.
- Single-vertex versions FAIL: path - lambda_max is -4 at rad 3 (n = 14). The spider with 10 legs of length 3
  (rad 3, lambda(centre) = 10, path 7; search/lrad/spider.txt) kills any "path >= lambda(v) + c" for the v with
  lambda(v) >= l, so the zigzag-through-I idea cannot work vertex by vertex: the average is essential.
- The zigzag through an independent I in N(v) needs edges between the private outer neighbourhoods A_x; in
  bipartite graphs (inc_q) layer 2 is independent, so it would have to go through layer 3. Not pursued further.

PROVEN (Lean, `GreedyPath.lean`, standard axioms, no sorry):
- `e2_erase`, `exists_dense_core`: some nonempty s has every vertex with >= (sum of degrees)/(2n) = avgdeg/2
  neighbours inside s (maximise n e(s) - |E| |s|).
- `add_two_le_path_of_avgDegree`: C4-free, d >= 3, 2n(d - 1) < sum deg gives path >= d + 2, i.e.
  path >= floor(avgdeg/2) + 3 once avgdeg >= 4 (Gemini av1 "Proposition 1", now formal and with triangles).
- `conjecture133_of_radius_add_l_le_half_avgDegree`: 133 when rad + l <= floor(avgdeg/2) + 3.
- `path_ge_of_core_bound`: any bound "core with all degrees >= d forces path >= f d" transfers to the average.
  With f d = 2d - c this is exactly the reduction: path >= 2 delta - c (open, see above) implies
  path >= avgdeg - c. Coverage on the hard test graphs: unchanged (they have l close to avgdeg).

REMAINING: (K) at rad 3, i.e. path >= avgdeg + 3, or 133's own path >= l + 3; both need a genuinely
average-sensitive argument. The rad 2 case (path >= l + 2) is covered only when l <= max(4, delta, core,
floor(avgdeg/2) + 1).

## 2026-11-28 22:55 CET: (K) attempts and the radius-2 uncovered family (overnight, no Gemini)

(K) rad >= 3 implies path >= rad + avgdeg: NOT proven. Data (search/lrad/lrad2.c, all connected C4-free
graphs n = 12, 13, 14; logs lrad2_n*.log), min over graphs per radius:
- path - rad - avgdeg: rad 3: 0.000 (n = 12, 14), rad 4: >= 0.71, rad 5: >= 2.43, rad 6: >= 3.71; rad 1, 2: -0.77.
- path - rad - ceil(avgdeg): rad 3, 4: >= 0, rad 5: >= 2. So even the rounded-up (K) holds for rad >= 3, n <= 14.
- path - rad - (smallest degree that is >= avgdeg): FAILS at every radius (rad 3: -7). Choosing a single
  "above average" vertex and extending at it does not work; hubs are the problem (as with the spider).
- Extremal rad-3 graph (n = 14, path 6, avgdeg 3): a hub of degree 8 carrying 4 triangles (13-0-7, 13-1-8,
  13-5-10, 13-6-11) plus a small gadget on 2, 3, 4, 9, 10, 11, 12; nine vertices of degree 2. The hub inflates
  the average degree while every induced path can use at most two of its neighbours next to it.
Attempts that failed (reasons):
- Maximal-path ends: if an induced path cannot be extended at its end e then |path| >= deg(e) (C4-free count:
  every other path vertex blocks at most one neighbour of e). So all ends of maximal paths have degree <= path,
  but vertices of degree > path are simply never ends, and no counting step was found that makes them pay
  through their low-degree neighbours.
- Core route: `path_ge_of_core_bound` reduces any average bound to path >= 2 delta - c on dense cores, which
  is open (literature section above). The proven core bound only gives floor(avgdeg/2) + 3.
- Two-sided geodesic from v through private outer neighbourhoods A_x (pairwise disjoint in C4-free graphs)
  gives about 2 ecc(v) + 1 vertices (Chung-like), with no dependence on deg(v).

RADIUS 2 (search/rad2): an explicit family NOT covered by any proven theorem, where 133 holds with huge slack.
Construction (tree2.py D t seed): centre c, D children, t grandchildren each, then a random girth-5 process
inside layer 2 (edges only between different parents). Girth 5, rad 2, l = avgdeg.
  D t    n   delta degen  l      l - max(4, delta, degen, floor(avgdeg/2)+1)   need rad+l   path (lip)
  6 5    37  3     4      4.92   0.92                                          6.92         21 (exact)
  8 6    57  4     4      5.68   1.68                                          7.68         30 (exact)
  10 8   91  5     5      6.90   1.90                                          8.90         >= 41
  12 10  133 6     6      8.11   2.11                                          10.11        >= 51
  8 12   105 4     5      7.12   2.12                                          9.12         >= 48
  15 6   106 5     6      7.34   1.34                                          9.34         >= 43
  20 5   121 5     6      7.59   1.59                                          9.59         >= 45
Annealing (sa2.py) at n = 24 did not find l > 4 at rad 2 (small n caps l); the construction does.

PROVEN this chunk: nothing new in Lean (no solid sub-step found that widens coverage beyond what is committed).

## 2026-11-28 23:03 CET: radius-2 structure (overnight, no Gemini)

STRUCTURE (paper, C4-free, centre c with ecc 2; N1 = N(c), N2 = the rest, e2 = edges inside N2):
- every y in N2 has exactly one neighbour (its parent) in N1; N1 induces a matching; children of one parent
  have no common neighbour in N2.
- lambda(c) <= |N1|, lambda(x) <= |C_x| + 1 for x in N1 (c and its matching partner are adjacent),
  lambda(y) <= deg(y) = 1 + deg_N2(y). Summing: n l <= 2(n - 1) + 2 e2, so l <= 2 + 2 e2 / n.
  Checked on every rad-2 C4-free graph n = 10, 12, 13, 14 (search/rad2/r2c.c): min of 2 + 2e2/n - l over the
  best centre is 0.143 (n = 14), never negative.
- Hence 133 at rad 2 would follow from path >= 4 + 2 e2 / n, but that is FALSE in general
  (min path - 4 - 2e2/n = -0.429 at n = 14 with the best centre, -0.714 with the worst; 665531 graphs), so the reduction loses a bit.
- The induced subgraph on N2 is an arbitrary C4-free graph apart from the parent constraints, and an induced path
  of G[N2] extends by at most 2 (parent, then c). So rad 2 reduces again to an average-degree bound
  (path(G[N2]) about avgdeg(G[N2]) * |N2| / n + 2) and hits the same factor-2 wall as before: the core bound
  only gives degeneracy(G[N2]) + 2 >= e2/|N2| + 2.
- A "path >= degeneracy + 4" type bound would not cover the family either (D 12 t 10 needs 10.11 with
  degeneracy 6; D 8 t 12 needs 9.12 with degeneracy 5).
- No proof found that covers the radius-2 family (path there is 21..51, need 7..10).

(K) rad 3: one more negative data point. In the tight 14-vertex graph (degrees 2, 4, 8; avgdeg 3; path 6) no
vertex v with deg(v) >= avgdeg has path >= rad + deg(v) (degree-4 vertices would need 7). So any proof must mix
the degree-2 and degree-4 vertices (a genuinely averaging / discharging argument); every "choose one good vertex"
strategy is ruled out by this graph.

PROVEN this chunk: nothing new in Lean.

## 2026-11-28 23:40 CET: literature search (induced paths vs average degree) and a girth-5 reformulation

LITERATURE (read on arXiv; no result gives induced path >= avgdeg + c or >= 2 delta - c for C4-free graphs):
- Aravind, Cambie, Cames van Batenburg, de Joannis de Verclos, Kang, Patel, "Structure and colour in triangle-free graphs",
  EJC 28(2) (2021) P2.47, arXiv:1912.13328.
  Lemma 13: "every K_{2,t}-free graph of minimum degree d contains induced cycles of ceil((d-1)/(t-1)) distinct lengths,
  and, in particular, some induced cycle of length at least 2 + ceil((d-1)/(t-1))" (t = 2: induced cycle >= d + 1).
  Lemma 16: "In any graph of girth at least 5 and minimum degree d >= 2, there are d! distinct induced paths of order
  d + 2 starting at any vertex." Theorem 14 needs girth >= 16k + 5. After Thm 14 they write it is only "conceivable"
  that girth 5 forces an induced cycle of length Omega(d^{3/2}) (best possible by the Erdos-Renyi polarity graph).
- Hunter, Milojevic, Sudakov, Tomon, "Kovari-Sos-Turan theorem for hereditary families", arXiv:2401.10853,
  Proposition 3.2: ex*(n, T, 2) <= 2tn, i.e. a C4-free graph with more than 2tn edges contains every tree on t
  vertices as an induced subgraph. For paths this is induced path >= avgdeg/4: weaker than our core bound
  floor(avgdeg/2) + 2 (add_two_le_path_of_avgDegree).
- Bourneuf, Bucic, Cook, Davies, "On polynomial degree-boundedness", arXiv:2311.03341, Thm 1.1; Girao-Hunter /
  Du-Girao-Hunter-McCarty-Scott (IMRN 2025, rnaf025); HMST Thm 1.6-1.7: average degree <= poly(s) for K_{s,s}-free
  graphs with no induced subdivision of H. Asymptotic, constants far too large to give avgdeg + 3.
- Galvin-Rival-Sands (1982), Nesetril-Ossona de Mendez (Sparsity, 2012, Thm: k-degenerate + path of order n gives
  induced path >= loglog n / log(k+1)), Defrain-Raymond arXiv:2304.09679, Duron-Esperet-Raymond arXiv:2411.08685,
  Couetoux-Defrain-Raymond arXiv:2507.22509, arXiv:2411.19173: all relate ordinary paths to induced paths
  (loglog n scale); irrelevant to degree bounds.
- Draganic-Glock-Krivelevich, "Short proofs for long induced paths", CPC 31 (2022), arXiv:2106.08975: random and
  expander graphs only.
- Fox-Loh-Sudakov arXiv:0803.1637: induced trees of order sqrt(n) in triangle-free graphs (trees, not paths).
Conclusion: in the literature the best explicit degree bound for induced paths in C4-free / girth-5 graphs is
delta + 2; nothing in terms of the average degree beats our floor(avgdeg/2) + 2.

GIRTH-5 REFORMULATION (new observation, paper):
- If G has girth >= 5 then N(v) is independent, so lambda(v) = deg(v) and l = avgdeg exactly.
  So for girth >= 5, WOWII 133 is EXACTLY (K): path >= rad + avgdeg.
- In general C4-free graphs N(v) is a matching plus isolated vertices, so lambda(v) = deg(v) - t(v) (t(v) = triangles
  at v) and l = avgdeg - 3T/n with T the number of triangles.
- The whole uncovered radius-2 family (search/rad2/t_*.txt) is triangle-free (checked: 0 triangles in all 7).
- Conjecture G5 ("average-degree Lemma 16"): every graph of girth >= 5 containing a cycle has an induced path on
  at least avgdeg + 2 vertices. Tight for C5 and the Petersen graph. G5 implies 133 for all girth-5 graphs of
  radius 2, which covers the radius-2 family. Data: all connected girth >= 5 graphs with min degree >= 2,
  n <= 16 (3,085,830 graphs at n = 16): min slack 0 (n = 5, 10), 1.375 at n = 16 (search/g5avg/g5_small.log;
  n = 17 running into g5_n17.log). Reduction to min degree >= 2 is easy: a graph with a cycle has m >= n, and
  deleting a leaf does not lower the average degree when m >= n.
- In girth 5 the end argument sharpens: if an induced path P cannot be extended at its end p1, the deg(p1) - 1 other
  neighbours of p1 have pairwise distinct first neighbours on P among p4..pk, so |P| >= deg(p1) + 2. High-degree
  vertices are never such ends, which is the same obstruction as before.
- Rooted data: in every connected girth-5 graph (n <= 14) every vertex starts an induced path of order > avgdeg
  (min margin 2/n, stars); with min degree >= 2 the margin is >= 1.38 (search/g5avg/root.c).
- G5 is NOT true for C4-free graphs with triangles (path >= l + 2 fails by 0.385 at n = 13), so triangles must be
  handled through the 3T/n term.

PROVEN this chunk: nothing new in Lean. G5 is open (it is the average-degree strengthening of Aravind et al. Lemma 16).

## 2026-11-28 23:50 CET: conjecture G5 round (no Gemini)

DATA:
- G5 (girth >= 5, min degree >= 2 => path >= avgdeg + 2), all connected graphs n = 17: 36,018,317 graphs,
  min slack 1.294 (search/g5avg/g5_n17.log). Together with the earlier runs: verified for all n <= 17;
  equality only at C5 and Petersen.
- Radius 2 only (search/g5avg/r2t.c): every connected girth-5 graph of radius 2, n <= 16 (172,317 graphs at
  n = 16, trees included), satisfies path >= 2 + avgdeg. Near-tight cases are depth-2 trees (slack 2/n) and
  C5 and Petersen (slack 0).
- Random skewed girth-5 graphs n <= 30 (11,989 graphs) and a simulated-annealing search (search/g5avg/sa5.c,
  n = 16..26) found nothing close: SA minima had slack >= 3.3, so small dense girth-5 graphs are far from tight.
  Observation: in girth 5, avgdeg^2 <= (sum deg^2)/n <= n - 1 (each vertex v has sum over N(v) of deg <= n - 1),
  and both tight graphs are Moore graphs with avgdeg = sqrt(n - 1).

ROOTED VERSION AND A FAILED INDUCTION:
- RC2: in every connected girth-5 graph on n >= 2 vertices, every vertex v starts an induced path with
  L(v) >= (2m + 2)/n > avgdeg vertices. Holds for all n <= 13 and the random sample (min n*L - 2m = 2, stars).
  If proven this would give path >= floor(avgdeg) + 1 for girth 5: the first bound with the FULL average degree,
  one short of G5.
- The natural Lemma-16 induction (L(v) >= 1 + L(G_u, u), G_u = component of u in G - (N[v] minus u)) does NOT
  close: the needed step "some u has 1 + (2e_u + 2)/n_u >= (2m + 2)/n" holds for all n <= 14 but FAILS on a
  29-vertex girth-5 graph (search/g5avg/ce.g6: v with 4 neighbours, a 24-vertex path each of whose vertices is
  joined to neighbour i mod 4 of v). There every G_u is a long sparse graph whose IH bound (about 2.4) is far
  below its true rooted path, so an induction on average degree alone loses; a stronger hypothesis (mixing in
  length or eccentricity) would be needed.

RADIUS 2 PLUS GIRTH 5 STRUCTURE (paper):
- Centre c, N1 = N(c) independent, each y in N2 has exactly one parent; each class C_x is independent; each
  N2 vertex has at most one neighbour in each class; two vertices of one class have no common neighbour.
- Target: path >= 2 + avgdeg = 4 + (2 e2 - 2)/n.
- Provable piece: take a core H of G[N2] with min degree k; delete C_x minus y (each vertex loses <= 1);
  Lemma 16 from y gives an induced path of order k + 1 avoiding C_x, then prepend x and c: path >= k + 3
  (one better than the existing core bound). This needs k >= 1 + (2 e2 - 2)/n and works when |N2| is at most about
  |N1| (average class size <= 1), but the family has class sizes 5 to 12 and fails it (e.g. D 6 t 5: e2 = 55, |N2| = 30,
  the guaranteed core has k = 2, giving 5, need 6.92). Not formalised, since it covers nothing new in the family.
- With class size t the target is about avgdeg(G[N2]) * t/(t + 1) + 2, i.e. close to G5 for G[N2] itself;
  parents can still act as connectors (y x' y'), which is why the real paths in the family are so long.
- End lemma for girth 5 (paper): an induced path non-extendable at end p1 has >= deg(p1) + 2 vertices. A "terminal
  vertex of degree >= avgdeg" does not always exist (flower of k pentagons sharing a vertex: only the centre has
  degree >= avgdeg and it is never such an end), so this alone cannot prove G5.

PROVEN this round: nothing new in Lean. G5 and RC2 remain open.

## 2026-11-29 00:29 CET RC2 closure refuted at large n, girth-5 counting argument refuted at n = 17

RC2 WITH A TWO-PARAMETER INVARIANT (search/g5avg/clos.c, closbig.py, closbig2.py):
- Candidate F(G, v) = max(ecc(v) + 1, (2m + 2)/n) closes the Lemma-16 step ("F(G, v) <= 1 + max over u in N(v)
  of F(G_u, u)") on all connected graphs n <= 13, 12,000 random graphs (genx.py) and ce.g6. Shifted versions
  (2m + 2)/n + theta for cyclic graphs (theta = 0.5, 1) already fail closure on small graphs.
- REFUTED at large n: closbig2.py builds a random girth-5 graph C (4000 vertices, avgdeg 8), a hub v with 80
  neighbours u_1..u_80, and joins every vertex of C to one u_i, keeping girth 5 (each vertex of C needs no
  vertex of the same class within distance 2). Result (seed 3, search/g5avg/closbig2_3.edges): girth 5,
  n = 4081, F(G, v) = (2m + 2)/n = 9.841, but every branch G_u has ecc(u) = 5 and density 8.029, so
  1 + max F(G_u, u) = 9.029 < 9.841. The hub edges carry the density, and deleting N(v) minus u throws them away.
- Consequence: no invariant built only from density and eccentricity can be pushed through this vertex-deletion
  induction. Any proof of RC2 along these lines needs a hypothesis that "sees" long induced paths inside a
  sparse-looking G_u (in this graph the real L(u) in G_u is far above 9). Smaller attempts (C of 300 vertices,
  or sparse C with avgdeg 5 to 6) failed to refute only because ecc(u) in G_u was large (6 to 7).

GIRTH-5 COUNTING ARGUMENT (search/g5avg/endk2.c, endk3.c, endkbig.c):
- Fact (paper): in girth 5, a neighbour w (not p2) of the end p1 of an induced path p1..pk that cannot extend
  the path is adjacent to some p_j with j >= 4, and distinct such w hit distinct p_j. So the number of
  extensions at p1 is at least deg(p1) - k + 2, and N_{k+1} >= N_k (A_k - k + 2), where N_k counts ordered
  induced k-vertex paths and A_k is the average degree of their end.
- Claim CC: k1 >= avgdeg + 2, where k1 is the first k with A_k <= k - 2. CC implies G5 directly.
  Held for all connected girth-5 graphs with min degree >= 2 for n <= 16 (n = 16: 3,085,830 graphs), for
  25,000 random 2-cores n <= 32. (With leaves allowed it fails already at n = 12, but G5 reduces to min degree
  >= 2 because deleting a leaf of a cyclic graph does not lower avgdeg.)
- REFUTED at n = 17: 14 of 36,018,317 graphs violate it, worst P????B?g?o?oGWDCGPBW?coC (search/g5avg/cc_ce.g6):
  avgdeg 3.059, k1 = 5 < 5.059, while its longest induced path has 12 vertices. The averaged bound loses too
  much; it would only give the weaker path >= floor(avgdeg) + 2 if a floor version held.
- Also tested: "A_k >= avgdeg for all k <= avgdeg + 2" fails already at n = 8 (endk.c).

RADIUS-2 ALTERNATION (child, parent, child): with girth 5 every child has exactly one parent, so a path cannot
alternate child, parent, child, parent; parents can only be used as one-hop connectors between children of the
same class. Such hop paths give about min degree of G[N2] (previous section), not 2 + avgdeg. No new attempt
beyond that analysis.

PROVEN this round: nothing new in Lean. RC2 and G5 remain open; two natural proof routes are now ruled out by
explicit graphs. The exhaustive G5 run at n = 18 (g5_n18.log) is still running in the background.

## 2026-11-29 01:21 CET weighted counting, rooted conjectures RH and RG+, closure fails again at a hub

WEIGHTED COUNTING (search/g5avg/endw.c). Path weight w(P) = deg(v1)^g * prod over v2..vk of (deg - 1)^b. Claim: for
4 <= k < avgdeg + 2, sum over induced k-paths of w(P) (deg(end) - k + 2) > 0. This is sufficient for G5, since some
k-path then has an end of degree >= k - 1 and extends (girth-5 end count).
- Alon-Hoory-Linial style non-backtracking weights (b = -1) FAIL on all 14 bad n = 17 graphs (search/g5avg/cc_bad17.g6).
- Degree-favouring weights (b = 0.5, 1, 2, 4) pass all girth-5 graphs with min degree >= 2 for n <= 17 (36,018,317 at
  n = 17, endw_n17.log; worst ratio 0.029 at b = 0.5) and the random 2-cores. But positivity of any weighted sum is
  only an existence statement ("some k-path ends at a vertex of degree >= k - 1"). No provable estimate of the
  weighted end-degree distribution was found, so this is not yet a proof route. Margins shrink slowly with n.

NEW ROOTED CONJECTURES (both imply G5; girth >= 5, connected, has a cycle):
- RH (rh.c, rhbig.c): with D = ceil(avgdeg), every vertex of degree >= D starts an induced path on D + 1 vertices.
  Then the girth-5 end count extends that path at its start: path >= D + 2 >= avgdeg + 2. Held for all min degree >= 2
  graphs n <= 17 (rh_n17.log, 36,018,317 graphs, no failures), the 14 bad graphs, all graphs in search/g5 and the
  4081-vertex hub graphs. n = 18 is running. A purely local version is false: a vertex of any degree can have
  L = 4 when avgdeg < 3. The plain max-degree greedy fails at n = 15 (27 graphs) but greedy with tie branching works.
- RG+ (glue.c, rgbig.c): for every vertex r (all other vertices of degree >= 2), L(r) >= 2m/(n - 1) + 1. This is a
  rooted induced Erdos-Gallai statement for girth 5, the induced analogue of the rooted EG lemma (tight for
  cliques glued at r). It implies RH, and gluing k copies of (R, r) at r shows RH needs exactly this.
  Held for every rooted connected girth-5 graph n <= 16 (54,357,612 rooted graphs at n = 16, min slack 0.125)
  and every root of every min degree >= 2 graph at n = 17 (612,311,389 rooted graphs, rg_n17.log, no failures),
  and all big test graphs. Near-tight family: root, children, grandchildren, and degree-2 vertices linking back,
  where L(r) = 4 and 2m/(n - 1) -> 3 from below.
- Rooted G5 (every v has L(v) >= avgdeg + 2) is FALSE already at n = 10 (I?`@C`oF_, rg5.c).

BRANCH INDUCTION WITH RH TERMS (clos2.c, closrh.py). Invariant F = max(ecc + 1, [RH on the 2-core component]
ceil(avgdeg) + 1, optionally RC2 rounded). This closes on all connected girth-5 graphs n <= 14, rx.g6, rnd.g6, ce.g6
and the first hub graph (11 vs 11, tight). It FAILS on a second hub graph (closbig2_4.edges: C has 4000 vertices with
avgdeg 7.3, hub degree 80, n = 4081): F(G, hub) = 11 but 1 + max over branches = 10, while RH itself holds there.
Reason: hub edges raise avgdeg by almost 2 (9.16 vs 7.33 in each branch), and any branch bound capped by the
branch's own density loses that. Degree-based boosts cannot fix it: a flower of pentagons has a centre of huge
degree with L = 4. So one-step branch induction with density, eccentricity or degree invariants is dead. The deletion
(Erdos-Gallai style) proof of RG+ also stalls, because it reduces to "girth 5 and min degree d give an induced path of
about 2d vertices from r", which is false (Petersen) and in any case open.

LEAN: no new file. The girth >= avgdeg + 3 => G5 item needs a shortest-cycle-is-induced lemma for Mathlib walks.
That is not cheap, adds no 133 coverage, and compiling now would compete for memory with the running P7T build.

## 2026-11-29 02:18 CET: rooted conjecture RG+ for small L (paper proofs, no Gemini)
Details and proofs: search/rgplus/small_cases.md.
- RG+ (girth >= 5, root r, other degrees >= 2, L(r) <= l => 2m <= (l - 1)(n - 1)) is PROVEN ON PAPER for l <= 6:
  l = 4 exactly (2m = 3(n - 1) - |N1|), l = 5, and l = 6 via a minimal-counterexample argument (general
  reducibility lemma, depth lemma ecc <= l - 3, then two local lemmas and a short discharging).
- Consequence (paper): G5 holds for avgdeg <= 6, so WOWII 133 holds for triangle-free, C4-free graphs of radius 2
  with l = avgdeg <= 6. Lean still covers only l <= 4; nothing new in Lean (P7T build holds most of the RAM).
- Checks: l = 4, 5 statements verified on all rooted graphs n <= 16 (l45check.c). The l = 6 lemmas are only
  lightly testable (few small graphs with non-root degrees >= 3 and L <= 6); no failures (l6lem.c, rglem.c).
- Open: general l. The reducibility and depth lemmas hold for every l >= 5; the local lemmas are l = 6 specific.
- 02:22 CET addendum: covered by this on paper: the rad-2 family members t_6_5 (l 4.92) and t_8_6 (l 5.68). [Label corrected at 02:44 CET: an earlier version wrongly named t_10_8 and t_12_10.]
  Tried a shortcut for radius 2 (root = centre, claim L(c) >= avgdeg + 2): FALSE, already with min degree >= 2
  (n = 8, G?qa`o, slack -2; n = 14 slack -8; search/g5avg/ecc2.c). So radius 2 still needs RG+ for larger l.
  Next: RG+(7) (min counterexample has non-root degrees >= 4, ecc <= 4) by the same scheme as l = 6.
- 02:32 CET: self-contained write-up of RG+(6) and G5 for avgdeg <= 6: search/rgplus/rgplus6_proof.md.
  l = 7 in progress in small_cases.md: bottom layer N4 has degree <= 5 (proved); N3 vertices of degree >= 6 have
  <= 1 child and <= 2 laterals (proved); the up-neighbour class, N2 lemma and discharging are open.

## 2026-11-29 02:46 CET checkpoint: E2-RG+(7) proven on paper; one more rad-2 family member covered

- NEW (paper, search/rgplus/e2_rgplus7_proof.md): RG+(7) for roots of eccentricity <= 2. Minimal counterexample
  has s >= 3 on N2 (peeling inside the class), s <= 5 (two families of 7-vertex induced paths through a vertex w
  with s(w) >= 6 force a C4), and vertices with s = 5 are surrounded by >= 10 vertices with s = 3; discharging
  gives sum s <= 4|N2|. Not in Lean (P7T build still holds most of the RAM).
- Consequence via the centre shortcut: G5, hence 133, holds for rad-2 family member t_10_8 (avgdeg 6.90).
  Checked by script: all 7 family graphs have rad 2, girth 5, and centre 0 of degree D >= ceil(avgdeg).
- CORRECTION: the 02:22 addendum and rgplus6_proof.md named the wrong files (t_10_8, t_12_10). RG+(6) covers
  t_6_5 (4.92) and t_8_6 (5.68). Fixed in both files.
- Family now: covered t_6_5, t_8_6, t_10_8. Open: t_8_12, t_15_6, t_20_5 (need E2-RG+(8)), t_12_10 (needs E2-RG+(9)).
- Next: E2-RG+(8). Started: minimal counterexample has s >= 3, no two adjacent s = 3 vertices, and s <= 7
  (sketch: s >= 8 forces s = 3 on both ends of an edge). Open: discharging for s = 6, 7.
- Background: g5_n18 and rh_n18 still running.

## 2026-11-29 02:53 CET checkpoint: E2-RG+(8) partial
- search/rgplus/e2_rgplus8_partial.md: minimal counterexample has s in [3, 7]; s = 7 vertices have all of V2(w)
  low (s <= 4); s = 6 vertices have V2(w) with s <= 5 and a rigid shape for s = 5. With "V2(w) low" for all high
  w, the discharging closes (each vertex has <= 1 high neighbour). OPEN: s = 6 with a Hoffman-Singleton-like
  neighbourhood. So E2-RG+(8) is NOT proven; t_8_12, t_15_6, t_20_5 stay uncovered.

## 2026-11-29 02:58 CET checkpoint: class-deletion lemma, two more rad-2 members covered
- NEW (paper, search/rgplus/class_deletion.md): for ecc(r) <= 2 with H = G[N2] connected,
  sum_{N2} s <= k|N2| + sum_{C(P)} (2s - k) for every parent P (k = l - 3), using RG+(l - 2) on each component
  of H - C(P) rooted at one vertex of C(P) (paths r P y ... are induced). Averaging over P gives E2-RG+(l)
  whenever |N2| <= |N1|(|N1| - 2), for every l <= 8 (needs only the proven RG+(6)).
- Covered now by theorem (centre shortcut, script-checked hypotheses): t_6_5, t_8_6 (RG+(6)), t_10_8
  (E2-RG+(7)), t_15_6, t_20_5 (Theorem B, l = 8). Open: t_8_12 (classes too big for Theorem B; E2-RG+(8)
  unconditional is partial) and t_12_10 (Theorem B with l = 9 would need full RG+(7)).
- Sanity check: ballcheck.py, 2225 random rooted graphs, no failures.

## 2026-11-29 03:06 CET checkpoint: E2-RG+(8) proven on paper; 6 of 7 rad-2 family members covered
- NEW (paper, search/rgplus/e2_rgplus8_proof.md): RG+(8) for roots of eccentricity <= 2, no size condition.
  The open s = 6 case closed by an index-counting lemma: inside V2(w) a vertex with s = 5 has <= 2 such
  neighbours, so at least 2/5 of V2(w) is low, and the discharging goes through.
- Family coverage by theorem (centre shortcut): t_6_5, t_8_6 (RG+(6)), t_10_8 (E2-RG+(7)), t_8_12, t_15_6,
  t_20_5 (E2-RG+(8)). Open: t_12_10 (avgdeg 8.11, needs E2-RG+(9) or full RG+(7) via class deletion).
- Random search (e2sa.c) for E2 instances with L(r) <= 7, 8: best margins -134 .. -195, far from tight.
- Next: E2-RG+(9) (min s is 4 there and adjacent low pairs are not reducible; 5-cycles of s = 4 vertices are).

## 2026-11-29 03:09 CET checkpoint: all 7 rad-2 family graphs covered on paper
- NEW (paper, search/rgplus/double_extension.md): at a centre c of eccentricity 2, an induced path from c on L0
  vertices extends by two at the c end (a fresh neighbour z of c, then a child of z) when deg(c) >= L0 - 1 and all
  neighbours of c have degree >= L0. With E2-RG+(8) this gives G5 for 7 < avgdeg <= 9 under those degree conditions.
- t_12_10 (avgdeg 8.105) is covered this way. Table: search/rad2/coverage_table.md (script coverage.py): every family
  graph is covered by RG+(D <= 6), E2-RG+(7), E2-RG+(8), or E2-RG+(8) + double extension. All paper, none in Lean.
- Caveat: the family tree2(D, t) is infinite and its avgdeg grows with D and t; members with avgdeg > 9 need
  E2-RG+(l) for larger l. The seven explicit graphs are covered.

## 2026-11-29 03:16 CET checkpoint: radius-2 theorem collected; double extension in Lean
- search/rgplus/radius2_theorem.md: Theorem R2 (paper). For G connected, girth >= 5, min degree >= 2, a = avgdeg,
  c with ecc(c) <= 2: induced path >= a + 2 if (A) a <= 6, or (B) a <= 8 and deg(c) >= ceil(a), or (C)
  l - 1 < a <= l + 1 (l = 5..8), deg(c) >= l, all neighbours of c of degree >= l + 1. Gives 133 for triangle-free
  C4-free radius-2 graphs meeting one of these at a centre.
- LEAN (commit babc84b): lean/OpenMath/DoubleExt.lean, theorem double_extension: in a C3/C4-free graph an induced
  path c p a_1..a_j (j >= 1) with deg(c) >= j + 1 and all neighbours of c of degree >= j + 2 extends to
  y z c p a_1..a_j. Standard axioms, no sorry. Needs no eccentricity hypothesis. Compiled standalone against
  the Mathlib oleans in about 2 s and little RAM (fc/ untouched, nothing written there).
- Lean cost of the rest: E2-RG+(7), E2-RG+(8) need minimal-counterexample induction with vertex deletion plus
  fractional discharging; estimate thousands of lines. Not started.

## 2026-11-29 03:22 CET checkpoint: n = 18 done; Lean reduction for radius 2; general-l analysis
- n = 18 EXHAUSTIVE RUNS FINISHED (commit 35a745e): 480,428,214 girth-5 graphs with min degree >= 2 on 18 vertices.
  G5 (path >= avgdeg + 2) and 133 hold, min slack 0.333 (g5_n18.log); RH has no failure (rh_n18.log).
- LEAN (commits babc84b, 20aed88, d793ad9; lean/OpenMath/DoubleExt.lean, 270 lines, standard axioms, no sorry):
  double_extension, single_extension, IndPath.take, radius2_B, radius2_C (Theorem R2 reduction for every l >= 2,
  E2-RG+(l) at the centre as hypothesis RGAt G l c), min_degree_path (min degree >= k >= 2 gives an induced path
  on k + 2 vertices, so G5 whenever min degree >= avgdeg). Compiles standalone in about 2 s with little RAM.
- GENERAL RADIUS 2 (search/rgplus/general_radius2.md, commit fb5669f): the double-extension argument is general in l
  (conditional theorem above), but its input E2-RG+(l) is proven only for l <= 8. k >= 3 extensions at a radius-2
  centre need high degree everywhere, where the greedy bound already wins. New parent-rooted reduction (ii):
  RG+(l - 1) gives E2-RG+(l) when H is connected and b <= (l-3)a^2/(a-2); like class deletion it needs RG+ at a
  lower level with arbitrary roots, so E2-RG+ does not feed itself. Unconditional coverage stays at Theorem R2.

## 2026-11-29 03:25 CET checkpoint: answer to "general radius-2 theorem?"
- general_radius2.md sections 5, 6 (commits 9fe8cd7, 23742ad): (a) at any radius, G5 holds for 6 < avgdeg <= 7 when
  some vertex has degree >= 6 and all its neighbours degree >= 7 (RG+(6) + double extension); (b) the R2 argument
  works at any vertex whose radius-2 ball B has 2e(B) > (l-1)(|B|-1), l <= 8; (c) E2-RG+(l) is automatic when
  deg(r) <= l - 2 (s <= a - 1).
- E2-RG+(9) not attempted in full: minimum s is 4, s = 4 vertices only induce a forest (cycles reducible), and the
  chain lemma would need 9-vertex chains; judged too long to do reliably tonight. This is the next step for
  avgdeg in (8, 10].

## 2026-11-29 03:55 CET checkpoint: E2-RG+(9) and RG+(7) rounds
- E2-RG+(9) (search/rgplus/e2_rgplus9_partial.md, commits 442d606 .. 46f526a): strong form E2S(l) with reducible
  sets; general Lemma C_l for all l (chain ends from a vertex of s >= 2l - 8 have s <= l - 5), computer-checked on
  89,061 chains with L(r) <= l (0 violations; control with L(r) <= 12 fails in about half). l = 9 MC: s >= 4,
  s = 4 vertices acyclic, s <= 9 (5-cycle argument), s = 9 makes V2 low, s = 8 donor side done. Open: s = 7
  (7 blocking conditions on 6 indices), which is harder than the l = 8 hard case. Chain existence fails for l >= 10,
  so this method is l <= 9 only.
- RG+(7) any root (search/rgplus/rgplus7_partial.md, commits 7243790, 3764fb9): MC has min degree >= 4, degree-4
  vertices acyclic, ecc(r) <= 4 (for every l >= 7: ecc <= l - 3), G[N4] a matching, each N3 vertex has <= 1 N4
  neighbour, Lemma A7: N4 degrees <= 5. Open: N3 and N2 lemmas and the discharging.

## 2026-11-29 03:57 CET checkpoint: rooted class deletion (any radius)
- search/rgplus/rooted_class_deletion.md (commit 21e6378, paper, numerically checked on 13,782 rooted cases):
  RG+(l - 2) gives RG+(l) at a root r with G - N[r] connected and |N2| <= a(a-2) + 2(a-l+1)|N3+|/(l-3).
  With RG+(5), RG+(6): RG+(7), RG+(8) at such roots. Corollary: G5 for any girth-5 graph (any radius) with
  avgdeg <= 8 having a vertex c with deg(c) >= ceil(avgdeg), average neighbour degree <= deg(c) - 1 and G - N[c]
  connected; and for 8 < avgdeg <= 9 with the double-extension degree condition at c.

## Checkpoint 04:01 CET
- RG+(7): added (Q3) per-class and (Q4) parent-rooted necessary conditions on the MC root (52cb448). Psi-decomposition test
  (psi_check.py) is uninformative on random graphs (slack >= 10). N3-layer lemma and discharging still open.
- E2-RG+(9): still reduced to sigma = 7; the chain method gives U >= -1 there and yields nothing. Stalled.
- Decision: stop new attacks; report now (both remaining targets need a genuinely new idea, not more case work).

## Checkpoint 04:37 CET
- New angle: core reformulation (search/dense/README.md, b494d87). RG+(7) follows from (K4): no rooted girth-5 graph
  with all non-root degrees >= 4 and L(r) <= 7. Dense searches never produce such a core; E2 cores with s >= 3 appear
  only from l = 9 on. Caveat: (K4) for an arbitrary root implies every girth-5 graph with min degree 4 has an induced
  path on 8 vertices, which is beyond the known delta + 2 bound, so it may be hard.
- Tried a local-configuration SAT (search/locsat/locsat.py, CEGAR with a free vertex pool): pool symmetry makes the
  lazy cuts explode (100k+ rounds even on the trivial depth-6 sanity case). Abandoned.
- Now: hand proof that N4 is empty under (K4) hypotheses (no counting needed).

## Checkpoint 04:48 CET
- Theorem N4 (search/rgplus/k4_n4.md, 7f371b0): any rooted girth-5 graph with non-root degrees >= 4 and L(r) <= 7 has
  ecc(r) <= 3. So the RG+(7) MC has only layers N1..N3. RG+(7) now reduces to the N3 inequality (N3) in k4_n4.md.
- Lemma 13 of Aravind-Cambie et al. checked (paper fetched): linear only (induced cycle >= d + 3), nothing new.
- Direction (a) (sigma = 7 at l = 9): not advanced this round.

## Checkpoint 04:56 CET
- Lemma U6 (eff90a6): in the RG+(7) MC every N3 vertex has |U| <= 6 (<= 5 if it has N3 neighbours). The path-counting
  method stops there (two valid indices give only deg <= 5 at the end vertex).
- Tested a "strong rooted form" 2m <= (l - 1)(n - 1) - c deg(r) (strong_check.py): consistent on random graphs
  (l = 5: Petersen gives c = 2 exactly), but plugging it into rooted class deletion does not help when a component
  attaches to several children of P. Not pursued.
- Open: the N3 inequality sum_{N3}(2|U| + |S| - 6) <= 4|N1|. Needs control of N3 laterals and of |U| in 3..6;
  an RG+(6)-style Lemma A/B plus discharging looks like the right shape but is several hours of case work.

## Final checkpoint of this run (05:02 CET)
- Local search for "an N3 vertex whose radius-2 ball has all degrees >= 4" (search/locsearch/n3loc.c): never succeeds,
  but calibration shows it also fails at L(r) <= 10, where such balls certainly exist, so this is no evidence.
- Proven tonight on paper (not in Lean): Theorem N4 (k4_n4.md: the RG+(7) MC has ecc <= 3), Lemma U6 (|U(y)| <= 6 on
  N3), the reduction of RG+(7) to the N3 inequality, and the core reformulation (search/dense/README.md).
- Dead: weak-form parent passing for sigma = 7 at l = 9 (e2_rgplus9_partial.md); local SAT with a free pool.
- Open: N3 inequality sum_{N3}(2|U| + |S| - 6) <= 4|N1|; the hard cases are N3 vertices with no N3 neighbours and
  |U| in 4..6, and N3 vertices with many N3 neighbours. Stopping early: no line of attack left that fits tonight.

## Checkpoint 05:13 CET (run until about 07:20)
- Theorem A7 on paper (search/rgplus/k4_n4.md, f586382): in the RG+(7) minimal counterexample every N3 vertex has
  degree <= 6, and an N3 vertex of degree >= 5 has all its neighbours in N2. Proof: lemmas theta (88b95b5), kappa
  (3460c29, k = 3, 4), lambda (ba0fb35, k = 2), mu (f586382, k = 1), with epsilon (k >= 5) and U6 from before.
  This is the RG+(7) analogue of Lemma A in the RG+(6) proof. Paper only; deserves a careful second read.
- Consequence: in the degree form Phi = sum_N2 (deg - 5) + sum_N3 (deg - 6) <= 4|N1| all N3 terms are <= 0. What is left
  is the N2 side (Lemma B7: N2 vertices of degree >= 6, which never end an induced 7-path) and the discharging.

## Final checkpoint of the last run (05:27 CET)
- New since 05:13: lemma nu (6c23305) and lemma xi (ca65956): N3 vertices with 5 or 6 up-neighbours are impossible.
  THEOREM (paper): under (H4) every N3 vertex has degree exactly 4 (k4_n4.md, summary header c0e56ab).
- Reduction (5b5888b): in the MC, G[N3] is a forest and sum_{N3}(|U| - 2) = 2 c3 (c3 = number of its components), so
  RG+(7) follows from c3 <= 2|N1| + (4|N2| - sum_N2 s)/2. Lemma omicron (33eb9ad): each component is a tree of
  diameter <= 3 (an 8-vertex induced path otherwise).
- Consolidated state: search/rgplus/rgplus7_state.md (045727c).
- Tried and not closed: a bound on c3 (needs an N2 Lemma B7 for degree >= 6 plus a discharging merged with the E2
  one; reducibility only gives lower bounds on c3); (K4) at the N3 layer (a degree-4 N3 vertex with 4 up-neighbours
  has locally consistent neighbourhoods, so a global argument is needed); the ecc-2 part of (K4) (greedy in G[N2]
  guarantees only 4 vertices, 6 are needed).
- Stopping here: the next step is a multi-hour Lemma B7 plus discharging, better done fresh with a second reader.

## Round "G5 first" (started 11:48 CET, 2026-11-29), checkpoint 12:20 CET
- NEW: G5 for average degree <= 7 (Theorem S7, search/g5heavy/README.md, de8df3c). Global minimal-counterexample
  argument instead of a rooted one: the S7 minimal counterexample has delta >= 4, degree-4 vertices form a forest,
  and every heavy vertex h (degree >= 7) has L(h) <= 7 by single extension, so (H4) holds at h; k4_n4.md then gives
  ecc(h) <= 3 and N3 degrees 4; N3 empty contradicts E2-RG+(7); N3 nonempty gives a leaf t with 3 up-neighbours,
  and a local SAT relaxation (girth 5, degrees >= 4, no induced 9-path anywhere, no induced 8-path from h) is UNSAT,
  re-checked by an independent encoding with Glucose4 + drat-trim (s VERIFIED).
  Status: paper + verified SAT certificate; depends on k4_n4.md and E2-RG+(7) (both referee CORRECT) and the new
  soundness argument of the relaxation (needs a second read). Not in Lean.
- Theorem N4 independently re-proved by SAT in the S7 setting (locsat.py, spec_s7_n4.py, 5e87e8d).
- Next: S8 (average degree in (7, 8], P10-free). Testing whether the same local lemmas hold with P10.

## Checkpoint 12:55 CET
- s7_proof.md (b398aed): clean write-up of Theorem S7, G5 for avgdeg <= 7. Finish simplified: by E2-RG+(7) on the
  radius-2 ball, it suffices that every N3 vertex has u <= 2 up-neighbours (no forest step needed).
- S8 (avgdeg in (7, 8]) reduced on paper to five finite local lemmas at a heavy root (N4 empty; deg + u <= 7 on
  N3), using E2-RG+(8). SAT runs for them are unresolved so far.

## Checkpoint 14:05 CET
- REVIEW_S7.md (01df6b4, independent referee): Theorem S7 CORRECT conditional on its refereed paper inputs;
  certificate re-verified with a separate encoding, solver and drat-trim. G5 now holds for avgdeg <= 7.
- S7 degree-free lemmas: u = 2, deg >= 5 certified (drat-trim VERIFIED); u = 1, deg >= 6 UNSAT, independent
  checker UNSAT, drat-trim re-run in progress; u >= 3, deg >= 5 still running. Goal: drop the dependence on
  "N3 degree 4".
- S8: reduction written (s8_reduction.md, 0ef8021, PAPER); lemmas L0-L4 unresolved, several runs hit the 2-2.5 GB
  memory caps.

## Final checkpoint of the "G5 first" round (14:40 CET)
- PROVEN (paper + verified SAT, refereed CORRECT in REVIEW_S7.md 01df6b4): G5 for average degree <= 7 (S7).
- Certified local lemmas toward a degree-free S7: N4 (SAT), u = 2 deg >= 5, u = 1 deg >= 6 (drat-trim VERIFIED);
  u >= 3 deg >= 5 open (runs slow), so S7 still uses k4_n4.md "N3 degree 4".
- S8 reduced on paper to local lemmas L0-L4 (s8_reduction.md); all SAT runs unresolved (memory and CEGAR blow-up).
- Bug found and fixed: early u1/u2 specs were unsound (sibling vs y_j coincidence); no result from them used.
