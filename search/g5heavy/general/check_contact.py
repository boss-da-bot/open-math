"""Brute-force test of the ball contact lemma (e2_allk.md, Lemma K) and the end rule (Lemma E).
Random girth >= 5 graphs; k = (longest induced path) - 1 (so no induced P_{k+2}); every root h; every induced
path P = h p x_0 .. x_{k-3} from h with all x_i in N2(h) ("ball path"). Check:
 (K1) every child y of a free z is adjacent to some x_i;
 (K2) if L(h) <= k and y is adjacent to exactly one x_i, then 1 <= i <= k-4;
 (E)  for every induced path from h ending at x that cannot be extended at x, s(x) <= (path vertices) - 3, where
      s(x) = number of N2 neighbours of x (only checked for x in N2 and paths inside N<=2)."""
import random, sys
sys.path.insert(0, '.')
from check_lemmaB import rand_g5, induced_paths_from, longest, layers
rng = random.Random(int(sys.argv[1])); its = int(sys.argv[2])
nK = nE = bad = nK2 = 0
for it in range(its):
    n = rng.randint(10, 18); adj = rand_g5(n, rng.randint(n, 4 * n), rng)
    L = longest(adj); k = L - 1
    if k < 4: continue
    for h in range(n):
        d = layers(adj, h)
        allp = induced_paths_from(adj, h, n)
        Lh_ok = max(len(q) for q in allp) <= k     # K2 assumes L(h) <= k (in the MC: single extension, deg h >= k)
        for P in allp:
            if len(P) < 3 or any(d[v] > 2 for v in P): continue
            x = P[-1]; Ps = set(P)
            # end rule inside the ball: extensions to N2 vertices only
            ext = [y for y in adj[x] if y not in Ps and d[y] == 2 and not any(z in Ps for z in adj[y] if z != x)]
            if not ext and d[x] == 2:
                s = sum(1 for y in adj[x] if d[y] == 2); nE += 1
                if s > len(P) - 3: bad += 1; print('E FAIL', n, h, P)
            if len(P) != k: continue
            xs = P[2:]; nK += 1
            for z in adj[h]:
                if z == P[1] or (adj[z] & (Ps - {h})): continue
                for y in adj[z] - {h}:
                    c = [i for i, v in enumerate(xs) if v in adj[y]]
                    if not c: bad += 1; print('K1 FAIL', n, h, P, z, y)
                    elif Lh_ok and len(c) == 1 and (nK2 := nK2 + 1) and not (1 <= c[0] <= k - 4): bad += 1; print('K2 FAIL', n, k, h, P, z, y, c)
print('ball k-paths', nK, 'K2 single-contact tests with L(h) <= k', nK2, 'end-rule paths', nE, 'failures', bad)
