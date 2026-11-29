"""Independent checker for locsat.py certificates (PATHS_OUT json). Rebuilds the model from the spec with its own
code (totalizer cardinality, own numbering), validates every blocking clause (induced LH-path from h, induced
LP-path, triangle, C4), solves with Glucose4 and writes a DRUP proof for drat-trim.
usage: python3 check_loc.py spec.py cert.json out.cnf out.drup"""
import sys, json
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
sp = {}; exec(open(sys.argv[1]).read(), sp)
cert = json.load(open(sys.argv[2]))
SLOTMIN = sp.get('SLOTMIN', 4)
nbr = {v: set() for v in sp['LABELLED']}
for u, v in sp['EDGES']:
    nbr[u].add(v); nbr[v].add(u)
V = list(sp['LABELLED']); par = {}; md = dict(sp['MINDEG'])
stack = []
for v, d in sp['MINDEG'].items():
    stack.append((v, sp.get('SLOTDEPTH', {}).get(v, 0), d - len(nbr[v])))
while stack:
    v, dep, k = stack.pop()
    for a in range(max(k, 0)):
        s = v + '.' + str(a); V.append(s); par[s] = v
        if dep > 0:
            md[s] = SLOTMIN; stack.append((s, dep - 1, SLOTMIN - 1))
assert sorted(V) == sorted(cert['names']), 'vertex sets differ'
pool = IDPool()
def e(u, v): return pool.id(('E',) + tuple(sorted((u, v))))
def act(v): return pool.id(('A', v))
F = [[act(v)] for v in sp['LABELLED']]
F += [[e(u, v)] for u, v in sp['EDGES']] + [[-e(u, v)] for u, v in sp.get('NONEDGES', [])]
for v, al in sp.get('ONLY', {}).items():
    F += [[-e(v, w)] for w in V if w != v and w not in al]
for s, o in par.items():
    F.append([-act(s), act(o)]); F.append([-act(s), e(s, o)])
    F += [[act(s), -e(s, w)] for w in V if w != s]
    i = int(s.rsplit('.', 1)[1])
    if i > 0: F.append([-act(s), act(o + '.' + str(i - 1))])
for v, d in md.items():
    lits = [e(v, w) for w in V if w != v]
    if v not in sp['LABELLED']:
        g = [pool.id(('G', v, j)) for j in range(d)]
        for x in g: F += [[x, act(v)], [-x, -act(v)]]
        lits = lits + g
    F += CardEnc.atleast(lits=lits, bound=d, vpool=pool, encoding=EncType.totalizer).clauses
if 'LAYERS' in sp:
    lo, hi = {}, {}
    for v in sp['LABELLED']:
        lo[v], hi[v] = (sp['LAYERS'][v], sp['LAYERS'][v]) if v in sp['LAYERS'] else (1, 10**6)
    for v in sp['LABELLED']:
        lo[v] = max(lo[v], sp.get('LB', {}).get(v, 0)); hi[v] = min(hi[v], sp.get('UB', {}).get(v, 10**6))
    order = sorted(par, key=lambda s: s.count('.'))
    for s in order:
        lo[s] = max(1, lo[par[s]] - 1, sp.get('LB', {}).get(s, 1)); hi[s] = min(hi[par[s]] + 1, sp.get('UB', {}).get(s, 10**6))
    for i, u in enumerate(V):
        for w in V[i + 1:]:
            if lo[u] > hi[w] + 1 or lo[w] > hi[u] + 1: F.append([-e(u, w)])
if 'LAYERS' in sp:
    K = sp.get('KMAX', 8)
    def dg(v, k): return pool.id(('D', v, k))
    for v in V:
        F += [[-dg(v, k), dg(v, k - 1)] for k in range(2, K + 1)]
        F.append([-dg(v, 1)] if v == 'h' else [dg(v, 1)])
        if v in sp['LAYERS']:
            d = sp['LAYERS'][v]
            if d >= 1: F.append([dg(v, d)])
            if d + 1 <= K: F.append([-dg(v, d + 1)])
        if v in sp.get('LB', {}) and sp['LB'][v] <= K: F.append([dg(v, sp['LB'][v])])
        if v in sp.get('UB', {}) and sp['UB'][v] + 1 <= K: F.append([-dg(v, sp['UB'][v] + 1)])
    for u in V:
        for w in V:
            if u != w: F += [[-e(u, w), -dg(u, k), dg(w, k - 1)] for k in range(2, K + 1)]
names = cert['names']
for cyc in cert['cycles']:
    c = [names[i] for i in cyc]
    assert len(set(c)) == len(c) in (3, 4)
    F.append([-e(c[i], c[(i + 1) % len(c)]) for i in range(len(c))])
for P in cert['paths']:
    assert len(set(P)) == len(P) and all(v in par or v in nbr for v in P)
    assert (len(P) == sp['LH'] and P[0] == 'h') or len(P) == sp['LP'], P
    F.append([-e(P[i], P[i + 1]) for i in range(len(P) - 1)] + [e(P[i], P[j]) for i in range(len(P)) for j in range(i + 2, len(P))])
with open(sys.argv[3], 'w') as fh:
    fh.write(f'p cnf {pool.top} {len(F)}\n')
    for c in F: fh.write(' '.join(map(str, c)) + ' 0\n')
S = Glucose4(bootstrap_with=F, with_proof=True)
r = S.solve()
print('clauses', len(F), 'paths', len(cert['paths']), 'cycles', len(cert['cycles']), 'result', 'SAT' if r else 'UNSAT')
if not r:
    with open(sys.argv[4], 'w') as fh:
        for l in S.get_proof(): fh.write(l + '\n')
