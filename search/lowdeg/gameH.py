# Reveal game for lemma (K): C4-free G, no induced P8, a vertex v with ecc(v) = e (4 <= e <= 6, since
# rad >= 4 and diam <= 6 without an induced P8), and NU pairwise non-adjacent neighbours u_1..u_NU of v
# with a(u_i) >= 2 (so each u_i has a neighbour at distance 2 from v). Claim: impossible (induced P8).
# Centres: c0 = v, c1 = x with dist(v, x) = e. Labels = true distances to the centres
# (coordinate 0 capped at e = ecc(v), coordinate 1 capped at 6 = max diameter).
# Moves: parent move (vertex at label d > 0 with no revealed neighbour at label d - 1), and the
# a2 move (u_i with no revealed neighbour at label 2 to v gets one). No minimum degree is used.
import sys, itertools, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'allTri'))
from gameK import has_ip, lip_end, nbr_sets, add, St
NU = int(os.environ.get('NU', '4'))
K = 2
memo = {}; nodes = 0
def caps(s): return (s.e, 6)
def label_options(s, S, fixed):
    rng = []
    for i in range(K):
        lo, hi = 1, caps(s)[i]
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
        if abs(L[0] - L[1]) <= s.e and L[0] + L[1] >= s.e: out.append(L)
    return out
class S2(St):
    __slots__ = ('e',)
def mk(adj, lab, e):
    s = S2(adj, lab, (0, NU + 1)); s.e = e; return s
def addS(s, S, L):
    c = add(s, S, L); return mk(c.adj, c.lab, s.e)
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
    kk = (s.e, tuple(s.adj), tuple(s.lab)); r = memo.get(kk)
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
    for e in (4, 5, 6):
        for xs in itertools.combinations_with_replacement(range(e - 1, min(e + 1, 6) + 1), NU):
            adj = [0] * (NU + 2)
            for i in range(1, NU + 1): adj[0] |= 1 << i; adj[i] |= 1
            lab = [(0, e)] + [(1, xs[i]) for i in range(NU)] + [(e, 0)]
            yield mk(adj, lab, e)
if __name__ == "__main__":
    D1 = int(sys.argv[1]); inits = list(initial_states()); print("initial", len(inits), "NU", NU, flush=True)
    for d in range(1, D1 + 1):
        bad = [i for i, s in enumerate(inits) if not win(s, d)]
        print("depth", d, "unsolved", len(bad), [(inits[i].e, inits[i].lab[1:NU+1]) for i in bad[:5]], "nodes", nodes, flush=True)
        if not bad: break
