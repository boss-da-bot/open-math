# Dense near-extremal search and the "core" reformulation (04:25 CET)

Tools: dense.c (annealed edge search, any radius, maximises m under girth 5 and L(r) <= l), dense2.c (same, maximises
the surviving (P1)-core), /tmp-built e2c = search/e2s/e2s.c with env SMIN (peel N2 vertices with s < SMIN).

Reformulation. The (P1) reduction says a minimal counterexample to RG+(l) has all non-root degrees > (l - 1)/2. So
  RG+(7) <= (K4): no connected rooted girth-5 graph with n >= 2, all non-root degrees >= 4 and L(r) <= 7.
  E2S(9) <= (E4): no E2 rooted graph (ecc 2) with nonempty N2, every N2 vertex with s >= 4 (s = 4 ones a forest), L(r) <= 9.
No counting or discharging is needed if these hold.

Data.
- dense/dense2, l = 7, n = 30..100: best 2m/(n - 1) about 3.5 (bound 6); the degree-4 core is always empty.
- geng -tf -d4 (girth 5, min degree 4): n = 19 (Robertson graph) min over roots of L = 9; n = 20 none exist.
- Hoffman-Singleton: min L = 20.
- E2 search (e2c), cores with s >= 3: none at l = 7, 8; they appear at l = 9. Calibration: the same search finds the
  Petersen-type tight configurations at l = 5 and s >= 2 cores at l = 6. So the data suggest
    (E3) E2 with every s >= 3  =>  L(r) >= 9.
- s >= 4 cores: none found for l = 9..12, but the random walk is too weak there (not evidence).
