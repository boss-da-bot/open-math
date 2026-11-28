# Independent re-implementation (brute force) of the claim proved by gameK.py with NO_H3=NO_H4=1:
#   G C4-free, min degree >= 3, all distances <= 4, q0..q4 a path with d(q0,q4) = 4, and a vertex r with
#   d(q2, r) = 4  ==>  G has an induced P8.
# Graph state: list of vertices with adjacency sets and distance vectors to centres (q0, q4, q2, r).
# Adversary options are enumerated by brute force over all subsets and all label vectors, checked with
# a direct 4-cycle test and direct distance-consistency tests.
import sys, itertools
from functools import lru_cache
CEN = (0, 4, 2, 5)

def induced_path8(n, E):
    adj = [set() for _ in range(n)]
    for a, b in E: adj[a].add(b); adj[b].add(a)
    def go(path):
        if len(path) == 8: return True
        for w in adj[path[-1]]:
            if w in path: continue
            if any(w in adj[p] for p in path[:-1]): continue
            if go(path + [w]): return True
        return False
    return any(go([s]) for s in range(n))

def has_c4(n, E):
    adj = [set() for _ in range(n)]
    for a, b in E: adj[a].add(b); adj[b].add(a)
    for a in range(n):
        for b in range(a + 1, n):
            if len(adj[a] & adj[b]) >= 2: return True
    return False

def consistent(n, E, L):
    for a, b in E:
        for i in range(4):
            if abs(L[a][i] - L[b][i]) > 1: return False
    for v in range(n):
        for i in range(4):
            if not (0 <= L[v][i] <= 4): return False
            if (L[v][i] == 0) != (v == CEN[i]): return False
            for j in range(4):
                dij = L[CEN[j]][i]
                if abs(L[v][i] - L[v][j]) > dij or L[v][i] + L[v][j] < dij: return False
    return True

def children(n, E, L, x, fixed):
    for r in range(n + 1):
        for S in itertools.combinations(range(n), r):
            if x not in S: continue
            E2 = E + tuple((s, n) for s in S)
            if has_c4(n + 1, E2): continue
            for lab in itertools.product(range(1, 5), repeat=4):
                if fixed is not None and lab[fixed[0]] != fixed[1]: continue
                L2 = L + (lab,)
                if consistent(n + 1, E2, L2): yield (n + 1, E2, L2)

@lru_cache(maxsize=None)
def win(n, E, L, depth):
    if induced_path8(n, E): return True
    if depth == 0: return False
    deg = [0] * n
    for a, b in E: deg[a] += 1; deg[b] += 1
    nb = [set() for _ in range(n)]
    for a, b in E: nb[a].add(b); nb[b].add(a)
    for x in range(n):
        mvs = []
        if deg[x] < 3: mvs.append(None)
        for i in range(4):
            if x != CEN[i] and not any(L[y][i] == L[x][i] - 1 for y in nb[x]):
                mvs.append((i, L[x][i] - 1))
        for f in mvs:
            if all(win(*c, depth - 1) for c in children(n, E, L, x, f)): return True
    return False

if __name__ == "__main__":
    depth = int(sys.argv[1])
    E = ((0, 1), (1, 2), (2, 3), (3, 4))
    tot = 0; bad = 0
    skip = set()
    if len(sys.argv) > 2:  # optional file of already confirmed states
        for line in open(sys.argv[2]):
            if line.strip().endswith("True"): skip.add(line.rsplit(")", 1)[0] + ")")
    for rq in itertools.product(range(5), repeat=5):
        L = tuple((i, 4 - i, abs(i - 2), rq[i]) for i in range(5)) + ((rq[0], rq[4], 4, 0),)
        if not consistent(6, E, L): continue
        tot += 1
        if str(rq) in skip: continue
        ok = win(6, E, L, depth)
        if not ok: bad += 1
        print(rq, ok, flush=True)
    print("initial", tot, "unsolved", bad)
