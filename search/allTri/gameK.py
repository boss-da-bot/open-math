# Multi-centre labelled reveal game for case (A) when every vertex lies in a triangle.
# Hypotheses on G (all true for a C4-free G with min degree >= 3, rad >= 4, no induced P8, using the
# Lean lemmas eight_le_path_of_dist_five and eight_le_path_of_endTri):
#  H1 C4-free, min degree >= 3.  H2 every distance is <= 4 (else P8 by dist-5 lemma).
#  H3 (L2) if dist(x,c) = 4 and z ~ x with dist(z,c) = 3, then x lies in a triangle avoiding z.
#  H4 every vertex lies in a triangle (noTri lemma + rad >= 4).
# Centres: c0 = q0, c1 = q4, c2 = q2 (geodesic q0..q4), c3 = r (a vertex with dist(q2, r) = 4, exists as rad>=4).
# Every revealed vertex carries its true distances to the 4 centres.
import sys, itertools, os
MINDEG=int(os.environ.get('MINDEG','3'))
NO_H3=os.environ.get('NO_H3')=='1'; NO_H4=os.environ.get('NO_H4')=='1'; NO_DEG=os.environ.get('NO_DEG')=='1'
TARGET = 8
K = 4
sys.setrecursionlimit(10000)
nodes = 0

def has_ip(adj, t=TARGET):
    k = len(adj)
    def ext(last, length, blocked):
        if length >= t: return True
        m = adj[last] & ~blocked; nb = blocked | adj[last]
        while m:
            w = (m & -m).bit_length() - 1; m &= m - 1
            if ext(w, length + 1, nb | (1 << w)): return True
        return False
    return any(ext(s, 1, 1 << s) for s in range(k))

def lip_end(adj, x):
    best = [0]
    def ext(last, length, blocked):
        if length > best[0]: best[0] = length
        m = adj[last] & ~blocked; nb = blocked | adj[last]
        while m:
            w = (m & -m).bit_length() - 1; m &= m - 1
            ext(w, length + 1, nb | (1 << w))
    ext(x, 1, 1 << x); return best[0]

class St:
    __slots__ = ('adj', 'lab', 'cen')
    def __init__(s, adj, lab, cen): s.adj = adj; s.lab = lab; s.cen = cen

def cdist(s, i, j):  # distance between centres i, j
    return s.lab[s.cen[j]][i]

def label_options(s, S, fixed):
    # all label vectors for a new vertex adjacent exactly to S (bitmask), with fixed {coord: value}
    rng = []
    for i in range(K):
        lo, hi = 1, 4
        m = S
        while m:
            t = (m & -m).bit_length() - 1; m &= m - 1
            lo = max(lo, s.lab[t][i] - 1); hi = min(hi, s.lab[t][i] + 1)
        if i in fixed:
            if not (lo <= fixed[i] <= hi): return []
            lo = hi = fixed[i]
        if lo > hi: return []
        rng.append(range(lo, hi + 1))
    out = []
    for L in itertools.product(*rng):
        ok = True
        for i in range(K):
            for j in range(i + 1, K):
                d = cdist(s, i, j)
                if abs(L[i] - L[j]) > d or L[i] + L[j] < d: ok = False; break
            if not ok: break
        if ok: out.append(L)
    return out

def nbr_sets(s, must):
    adj = s.adj; k = len(adj)
    M = [u for u in range(k) if must >> u & 1]
    for a, b in itertools.combinations(M, 2):
        if adj[a] & adj[b]: return []
    others = [u for u in range(k) if not must >> u & 1 and all(not (adj[u] & adj[x]) for x in M)]
    res = []
    def rec(i, Sm):
        if i == len(others): res.append(Sm); return
        rec(i + 1, Sm); u = others[i]
        m = Sm
        while m:
            x = (m & -m).bit_length() - 1; m &= m - 1
            if adj[u] & adj[x]: return
        rec(i + 1, Sm | (1 << u))
    rec(0, must)
    return res

def add(s, S, L):
    k = len(s.adj); adj = list(s.adj) + [S]
    for u in range(k):
        if S >> u & 1: adj[u] |= 1 << k
    return St(adj, s.lab + [L], s.cen)

def AND_add(s, must, fixed, depth, cont):
    # adversary adds a new vertex adjacent to a superset of 'must'; cont(child) must be True for all
    for S in nbr_sets(s, must):
        for L in label_options(s, S, fixed):
            if not cont(add(s, S, L)): return False
    return True

def in_tri_avoid(s, x, z):
    adj = s.adj; m = adj[x] & ~(1 << z) if z is not None else adj[x]
    while m:
        y = (m & -m).bit_length() - 1; m &= m - 1
        if adj[y] & adj[x] & ~((1 << z) if z is not None else 0): return True
    return False

def tri_move(s, x, z, depth):
    # reveal a triangle through x avoiding z
    adj = s.adj; k = len(adj)
    m = adj[x] & ~((1 << z) if z is not None else 0)
    while m:
        y = (m & -m).bit_length() - 1; m &= m - 1
        if adj[x] & adj[y]: continue
        if not AND_add(s, (1 << x) | (1 << y), {}, depth, lambda c: win(c, depth - 1)): return False
    if depth < 2: return False
    def second(c):
        w = len(c.adj) - 1
        return AND_add(c, (1 << x) | (1 << w), {}, depth - 1, lambda c2: win(c2, depth - 2))
    return AND_add(s, 1 << x, {}, depth, second)

def moves(s):
    adj = s.adj; k = len(adj); lab = s.lab
    sc = [lip_end(adj, v) for v in range(k)]
    order = sorted(range(k), key=lambda v: -sc[v])
    for x in order:
        # parents
        for i in range(K):
            if s.cen[i] == x: continue
            d = lab[x][i]
            m = adj[x]; ok = False
            while m:
                t = (m & -m).bit_length() - 1; m &= m - 1
                if lab[t][i] == d - 1: ok = True; break
            if not ok: yield ('par', x, i)
        if not NO_DEG and bin(adj[x]).count('1') < MINDEG: yield ('deg', x)
        # H3
        for i in (range(K) if not NO_H3 else []):
            if lab[x][i] == 4:
                m = adj[x]
                while m:
                    z = (m & -m).bit_length() - 1; m &= m - 1
                    if lab[z][i] == 3 and not in_tri_avoid(s, x, z): yield ('tri', x, z)
        if not NO_H4 and not in_tri_avoid(s, x, None): yield ('tri', x, None)

memo = {}
def key(s):
    return (tuple(s.adj), tuple(s.lab))

def win(s, depth):
    global nodes; nodes += 1
    if has_ip(s.adj): return True
    if depth <= 0: return False
    kk = key(s)
    r = memo.get(kk)
    if r is not None:
        if r[0] is not None and r[0] <= depth: return True
        if r[1] is not None and r[1] >= depth: return False
    res = False
    seen = set()
    for mv in moves(s):
        if mv in seen: continue
        seen.add(mv)
        if mv[0] == 'par':
            _, x, i = mv
            ok = AND_add(s, 1 << x, {i: s.lab[x][i] - 1}, depth, lambda c: win(c, depth - 1))
        elif mv[0] == 'deg':
            ok = AND_add(s, 1 << mv[1], {}, depth, lambda c: win(c, depth - 1))
        else:
            ok = tri_move(s, mv[1], mv[2], depth)
        if ok: res = True; break
    old = memo.get(kk, (None, None))
    if res: memo[kk] = (depth if old[0] is None else min(old[0], depth), old[1])
    else: memo[kk] = (old[0], depth if old[1] is None else max(old[1], depth))
    return res

def initial_states():
    # q0..q4 = 0..4, r = 5. labels: (d q0, d q4, d q2, d r)
    for rq in itertools.product(range(2, 5), range(3, 5), [4], range(3, 5), range(2, 5)):
        # rq[i] = dist(r, q_i); consecutive differ <= 1
        if any(abs(rq[i] - rq[i + 1]) > 1 for i in range(4)): continue
        adj = [0] * 6
        for i in range(4): adj[i] |= 1 << (i + 1); adj[i + 1] |= 1 << i
        lab = [(i, 4 - i, abs(i - 2), rq[i]) for i in range(5)]
        lab.append((rq[0], rq[4], 4, 0))
        # triangle inequalities between centres hold by construction
        yield St(adj, lab, (0, 4, 2, 5))

if __name__ == "__main__":
    D0 = int(sys.argv[1]); D1 = int(sys.argv[2])
    inits = list(initial_states())
    print("initial states", len(inits), flush=True)
    for d in range(D0, D1 + 1):
        bad = [i for i, s in enumerate(inits) if not win(s, d)]
        print("depth", d, "unsolved initial states", bad, "nodes", nodes, flush=True)
        if not bad: break
