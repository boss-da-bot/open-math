# Lemma (K) game with 4 centres. G C4-free, no induced P8 (so diam <= 6), rad >= 4.
# v has NU pairwise non-adjacent neighbours u_i with a(u_i) >= 2 (each has a neighbour at distance 2 from v).
# Centres: c0 = v, c1 = x with dist(v,x) = e = ecc(v) in 4..6, c2 = p = neighbour of v on a geodesic to x
# (dist(p,x) = e-1), c3 = y with dist(p,y) = f = ecc(p) in 4..6 (rad >= 4).
# Labels are true distances to the 4 centres, coordinate caps (e, 6, f, 6).
import sys, itertools, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'allTri'))
from gameK import has_ip, lip_end, nbr_sets, add, St
NU = int(os.environ.get('NU', '4')); K = 4
memo = {}; nodes = 0
class S4(St):
    __slots__ = ('cap',)
def mk(adj, lab, cen, cap):
    s = S4(adj, lab, cen); s.cap = cap; return s
def cd(s, i, j): return s.lab[s.cen[j]][i]
def label_options(s, S, fixed):
    rng = []
    for i in range(K):
        lo, hi = 1, s.cap[i]
        m = S
        while m:
            t = (m & -m).bit_length() - 1; m &= m - 1
            lo = max(lo, s.lab[t][i] - 1); hi = min(hi, s.lab[t][i] + 1)
        if i in fixed:
            if not (lo <= fixed[i] <= hi): return []
            lo = hi = fixed[i]
        if lo > hi: return []
        # non-neighbour of centre i must have label >= 2
        if not (S >> s.cen[i] & 1): lo = max(lo, 2)
        else: hi = min(hi, 1)
        if lo > hi: return []
        rng.append(range(lo, hi + 1))
    out = []
    for L in itertools.product(*rng):
        if all(abs(L[i] - L[j]) <= cd(s, i, j) <= L[i] + L[j] for i in range(K) for j in range(i + 1, K)):
            out.append(L)
    return out
def addS(s, S, L):
    c = add(s, S, L); return mk(c.adj, c.lab, s.cen, s.cap)
def AND_add(s, must, fixed, cont):
    for S in nbr_sets(s, must):
        for L in label_options(s, S, fixed):
            if not cont(addS(s, S, L)): return False
    return True
def moves(s):
    adj = s.adj; k = len(adj); lab = s.lab
    sc = [lip_end(adj, v) for v in range(k)]
    for x in sorted(range(k), key=lambda v: -sc[v]):
        for i in range(K):
            if s.cen[i] == x: continue
            d = lab[x][i]; m = adj[x]; ok = False
            while m:
                t = (m & -m).bit_length() - 1; m &= m - 1
                if lab[t][i] == d - 1: ok = True; break
            if not ok: yield ('par', x, i)
        if 1 <= x <= NU:
            m = adj[x]; ok = False
            while m:
                t = (m & -m).bit_length() - 1; m &= m - 1
                if lab[t][0] == 2: ok = True; break
            if not ok: yield ('a2', x)
def win(s, depth):
    global nodes; nodes += 1
    if has_ip(s.adj): return True
    if depth <= 0: return False
    kk = (s.cap, s.cen, tuple(s.adj), tuple(s.lab)); r = memo.get(kk)
    if r is not None:
        if r[0] is not None and r[0] <= depth: return True
        if r[1] is not None and r[1] >= depth: return False
    res = False
    for mv in moves(s):
        if mv[0] == 'par':
            _, x, i = mv
            ok = AND_add(s, 1 << x, {i: s.lab[x][i] - 1}, lambda c: win(c, depth - 1))
        else:
            ok = AND_add(s, 1 << mv[1], {0: 2}, lambda c: win(c, depth - 1))
        if ok: res = True; break
    old = memo.get(kk, (None, None))
    if res: memo[kk] = (depth if old[0] is None else min(old[0], depth), old[1])
    else: memo[kk] = (old[0], depth if old[1] is None else max(old[1], depth))
    return res
def initial_states():
    seen = set()
    for e in (4, 5, 6):
        for f in (4, 5, 6):
            cap = (e, 6, f, 6)
            # vertex list: 0 = v, 1..NU = u_i, then p (unless p = u_1), then x, then y
            for pmode, xy in itertools.product(('u1', 'new0', 'new1'), ('non', 'adj', 'same')):
                if xy == 'same' and f != e - 1: continue
                n = NU + 1 + (0 if pmode == 'u1' else 1) + (1 if xy == 'same' else 2)
                adj = [0] * n
                def E(a, b): adj[a] |= 1 << b; adj[b] |= 1 << a
                for i in range(1, NU + 1): E(0, i)
                p = 1 if pmode == 'u1' else NU + 1
                if pmode != 'u1':
                    E(0, p)
                    if pmode == 'new1': E(1, p)
                if xy == 'same': X = Y = n - 1
                else:
                    X = n - 2; Y = n - 1
                    if xy == 'adj': E(X, Y)
                cen = (0, X, p, Y)
                # enumerate labels
                def opts(w):
                    r = []
                    for L in itertools.product(*(range(0, cap[i] + 1) for i in range(K))):
                        ok = True
                        for i in range(K):
                            c = cen[i]
                            if (w == c) != (L[i] == 0): ok = False; break
                            if w != c and ((adj[w] >> c & 1) != (L[i] == 1)): ok = False; break
                        if ok: r.append(L)
                    return r
                choices = [opts(w) for w in range(n)]
                choices[0] = [L for L in choices[0] if L[1] == e]
                choices[p] = [L for L in choices[p] if L[1] == e - 1]
                choices[Y] = [L for L in choices[Y] if L[2] == f]
                order = list(dict.fromkeys([0, X, p, Y])) + [w for w in range(n) if w not in (0, X, p, Y)]
                labs = [None] * n
                def compatible(w, L):
                    for b in range(n):
                        if labs[b] is None: continue
                        if adj[w] >> b & 1 and any(abs(L[i] - labs[b][i]) > 1 for i in range(K)): return False
                    for i in range(K):
                        c = cen[i]
                        if labs[c] is not None:
                            for j in range(K):
                                if c == w: pass
                        # symmetry with centres already assigned
                        if labs[c] is not None and w in cen:
                            for j in range(K):
                                if cen[j] == w and labs[c][j] != L[i]: return False
                    # triangle inequalities, once all centres are assigned
                    if all(labs[c] is not None for c in cen if c != w):
                        for i in range(K):
                            for j in range(i + 1, K):
                                cj = cen[j]
                                d = L[i] if cj == w else labs[cj][i]
                                if not (abs(L[i] - L[j]) <= d <= L[i] + L[j]): return False
                    return True
                def rec(idx):
                    if idx == n:
                        yield mk(adj[:], list(labs), cen, cap); return
                    w = order[idx]
                    for L in choices[w]:
                        if compatible(w, L):
                            labs[w] = L
                            yield from rec(idx + 1)
                            labs[w] = None
                for st in rec(0):
                    # u_i (other than p) are interchangeable: dedupe by sorted labels
                    us = [st.lab[i] for i in range(1, NU + 1) if i != p and not (pmode == 'new1' and i == 1)]
                    k2 = (cap, pmode, xy, tuple(st.lab[w] for w in (0, X, p, Y)), tuple(sorted(us)),
                          st.lab[1] if pmode == 'new1' else None)
                    if k2 in seen: continue
                    seen.add(k2); yield st
if __name__ == "__main__":
    D1 = int(sys.argv[1]); inits = list(initial_states())
    if os.environ.get('SHARD'):
        a, b = map(int, os.environ['SHARD'].split('/')); inits = inits[a::b]
    if os.environ.get('SAMPLE'):
        import random; random.seed(1); inits = random.sample(inits, int(os.environ['SAMPLE']))
    print("initial", len(inits), "NU", NU, flush=True)
    for d in range(1, D1 + 1):
        bad = [i for i, s in enumerate(inits) if not win(s, d)]
        print("depth", d, "unsolved", len(bad), "nodes", nodes, flush=True)
        inits = [inits[i] for i in bad]
        if not bad: break
