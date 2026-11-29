"""model2: local relaxation builder v2 (used by export2.py -> pathprop). Adds parent chains.
Spec keys (python file): LP, LH, LABELLED, EDGES, NONEDGES, ONLY, MINDEG, SLOTDEPTH, SLOTMIN, LAYERS, LB, UB,
KMAX (distance cap, default 8), UBALL (upper bound on every distance; e.g. 3 when N4(h) is assumed empty),
PARENTS (True: every vertex except h gets a parent chain), PARCHAIN (chain length, default KMAX - 1),
PARENTED (dict v -> chain length c for selected vertices). A chain element with r steps of chain left below it
gets the parent requirement only at distances k <= r + 1 (so a vertex farther out simply has no requirement:
sound for any KMAX, no UBALL needed).
Soundness (greedy choice in the real graph G): labelled vertices are given distinct real vertices; then, in order,
each designated vertex gets real neighbours not yet chosen until its degree in the chosen set reaches MINDEG
(recorded in its degree slots), and each vertex v with PARENTS gets, if no chosen neighbour is one step closer to h,
one such real neighbour (recorded as its parent slot v^), and so on along the chain v^, v^^, ... The induced
subgraph on the chosen set satisfies every constraint below."""
import itertools
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def build(spec):
    LP, LH = spec['LP'], spec['LH']
    SLOTMIN = spec.get('SLOTMIN', 4)
    K = spec.get('KMAX', 8)
    UBALL = spec.get('UBALL', None)
    names = list(spec['LABELLED'])
    fixedadj = {v: set() for v in names}
    for u, v in spec['EDGES']:
        fixedadj[u].add(v); fixedadj[v].add(u)
    owner, kind, mindeg = {}, {}, dict(spec['MINDEG'])
    def degslots(v, depth, k):
        for a in range(k):
            s = f'{v}.{a}'; names.append(s); owner[s] = v; kind[s] = 'deg'
            if depth > 0:
                mindeg[s] = SLOTMIN; degslots(s, depth - 1, SLOTMIN - 1)
    for v, d in spec['MINDEG'].items():
        k = d - len(fixedadj[v])
        if k > 0: degslots(v, spec.get('SLOTDEPTH', {}).get(v, 0), k)
    chainlen = spec.get('PARCHAIN', (UBALL if UBALL else K) - 1)
    parented = {}   # vertex -> remaining chain length r: the parent requirement is imposed for distances k <= r + 1
    chains = {}
    if spec.get('PARENTS'):
        chains.update({v: chainlen for v in names if v != 'h'})
    chains.update(spec.get('PARENTED', {}))
    for v, c in chains.items():
        cur = v
        for i in range(c):
            s = cur + '^'; names.append(s); owner[s] = cur; kind[s] = 'par'
            parented[cur] = c - i; cur = s
        parented[cur] = 0   # last element: only k = 1 (edge to h) is required
    N = len(names); idx = {v: i for i, v in enumerate(names)}
    pool = IDPool()
    def E(a, b):
        if a > b: a, b = b, a
        return pool.id(('e', a, b))
    def A(a): return pool.id(('a', a))
    def G(a, k): return pool.id(('d', a, k))
    cl = []
    for v in spec['LABELLED']: cl.append([A(idx[v])])
    for u, v in spec['EDGES']: cl.append([E(idx[u], idx[v])])
    for u, v in spec.get('NONEDGES', []): cl.append([-E(idx[u], idx[v])])
    for v, al in spec.get('ONLY', {}).items():
        for w in names:
            if w != v and w not in al: cl.append([-E(idx[v], idx[w])])
    for s, o in owner.items():
        a = idx[s]
        cl.append([-A(a), A(idx[o])]); cl.append([-A(a), E(a, idx[o])])
        for b in range(N):
            if b != a: cl.append([A(a), -E(a, b)])
        if kind[s] == 'deg':
            i = int(s.rsplit('.', 1)[1])
            if i > 0: cl.append([-A(a), A(idx[f'{o}.{i-1}'])])
    for v, d in mindeg.items():
        a = idx[v]
        lits = [E(a, b) for b in range(N) if b != a]
        if v in spec['LABELLED']:
            cl += CardEnc.atleast(lits=lits, bound=d, vpool=pool, encoding=EncType.seqcounter).clauses
        else:
            g = [pool.id(('g', a, j)) for j in range(d)]
            for x in g: cl += [[x, A(a)], [-x, -A(a)]]
            cl += CardEnc.atleast(lits=lits + g, bound=d, vpool=pool, encoding=EncType.seqcounter).clauses
    # distances (order encoding, capped at K): G(a,k) = [dist(h, a) >= k]
    hi = idx['h']
    for a in range(N):
        v = names[a]
        for k in range(2, K + 1): cl.append([-G(a, k), G(a, k - 1)])
        cl.append([-G(a, 1)] if a == hi else [G(a, 1)])
        if v in spec.get('LAYERS', {}):
            d = spec['LAYERS'][v]
            if d >= 1: cl.append([G(a, d)])
            if d + 1 <= K: cl.append([-G(a, d + 1)])
        if v in spec.get('LB', {}) and spec['LB'][v] <= K: cl.append([G(a, spec['LB'][v])])
        if v in spec.get('UB', {}) and spec['UB'][v] + 1 <= K: cl.append([-G(a, spec['UB'][v] + 1)])
        if UBALL is not None and UBALL + 1 <= K: cl.append([-G(a, UBALL + 1)])
    for a in range(N):
        for b in range(N):
            if a != b:
                for k in range(2, K + 1): cl.append([-E(a, b), -G(a, k), G(b, k - 1)])
    # parent requirement: active v with dist exactly k >= 1 has an active neighbour u with dist exactly k - 1
    for v, r in parented.items():
        a = idx[v]
        for k in range(1, min(K - 1, r + 1) + 1):   # k = K means ">= K": never required
            lay = [-A(a), -G(a, k)] + ([G(a, k + 1)] if k + 1 <= K else [])
            if k == 1:
                cl.append(lay + [E(a, hi)]); continue
            zs = []
            for b in range(N):
                if b == a or b == hi: continue
                z = pool.id(('z', a, b, k)); zs.append(z)
                cl.append([-z, E(a, b)]); cl.append([-z, G(b, k - 1)])
                cl.append([-z, -G(b, k)])
            cl.append(lay + zs)
    for a, b, c in itertools.combinations(range(N), 3):
        cl.append([-E(a, b), -E(b, c), -E(a, c)])
    return dict(names=names, idx=idx, N=N, pool=pool, E=E, clauses=cl, LP=LP, LH=LH, h=hi)
