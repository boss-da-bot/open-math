import os
"""check2: check_loc2 extended with parent chains (spec key PARENTED: v -> chain length c), for model2/export2
certificates. Chain semantics re-encoded here from the statement: element u with r chain steps left, active, at
exact distance k <= min(KMAX - 1, r + 1) from h, has an active neighbour at exact distance k - 1 (k = 1: h itself).
Original docstring: Independent checker for locsat.py certificates (PATHS_OUT json). Rebuilds the model from the spec with its own
code (totalizer cardinality, own numbering), validates every blocking clause (induced LH-path from h, induced
LP-path, triangle, C4), solves with Glucose4 and writes a DRUP proof for drat-trim.
usage: python3 check_loc2.py spec.py file.blk out.cnf out.drup"""
import sys, json
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
sp = {}; exec(open(sys.argv[1]).read(), sp)
BLKF = sys.argv[2]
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
CH = {}; REM = {}
for v, c in sp.get('PARENTED', {}).items():
    prev = v
    for i in range(1, c + 1):
        u = v + '^' * i; V.append(u); CH[u] = prev; REM[prev] = c - i + 1; prev = u
    REM[prev] = 0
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
    for u in CH: lo[u], hi[u] = 1, 10**6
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
for u, o in CH.items():
    F.append([-act(u), act(o)]); F.append([-act(u), e(u, o)])
    F += [[act(u), -e(u, w)] for w in V if w != u]
if REM:
    assert 'LAYERS' in sp
    KK = sp.get('KMAX', 8)
    for u, r in REM.items():
        for k in range(1, min(KK - 1, r + 1) + 1):
            here = [-act(u), -dg(u, k), dg(u, k + 1)]
            if k == 1:
                F.append(here + [e(u, 'h')]); continue
            witness = []
            for w in V:
                if w in (u, 'h'): continue
                t = pool.id(('W', u, w, k)); witness.append(t)
                F += [[-t, e(u, w)], [-t, dg(w, k - 1)], [-t, -dg(w, k)]]
            F.append(here + witness)
# ---- locsat2 certificates: eager triangles, C4 lines, short path clauses ----
import itertools
Vset = set(V)
for a, b, c in itertools.combinations(V, 3):
    F.append([-e(a, b), -e(b, c), -e(a, c)])
never = set(-c[0] for c in F if len(c) == 1 and c[0] < 0)
nP = nC = 0
for line in open(BLKF):
    w = line.split()
    if not w: continue
    P = w[1:]
    assert all(v in Vset for v in P) and len(set(P)) == len(P), line
    if w[0] == 'C':
        assert len(P) == 4
        F.append([-e(P[i], P[(i + 1) % 4]) for i in range(4)]); nC += 1
    elif w[0] == 'P':
        assert (len(P) == sp['LH'] and P[0] == 'h') or len(P) == sp['LP'], P
        # girth clauses on consecutive vertices (valid), then the short clause they justify
        for i in range(len(P) - 3):
            F.append([-e(P[i], P[i + 1]), -e(P[i + 1], P[i + 2]), -e(P[i + 2], P[i + 3]), -e(P[i + 3], P[i])])
        c = [-e(P[i], P[i + 1]) for i in range(len(P) - 1)]
        c += [e(P[i], P[j]) for i in range(len(P)) for j in range(i + 4, len(P)) if e(P[i], P[j]) not in never]
        F.append(c); nP += 1
    else:
        raise ValueError(line)
with open(sys.argv[3], 'w') as fh:
    fh.write(f'p cnf {pool.top} {len(F)}\n')
    for c in F: fh.write(' '.join(map(str, c)) + ' 0\n')
if os.environ.get('NOSOLVE'):
    print('clauses', len(F), 'paths', nP, 'c4', nC, 'cnf written', flush=True); sys.exit(0)
S = Glucose4(bootstrap_with=F, with_proof=True)
r = S.solve()
print('clauses', len(F), 'paths', nP, 'c4', nC, 'result', 'SAT' if r else 'UNSAT', flush=True)
if not r:
    import shutil
    S.prfile.flush(); S.prfile.seek(0)   # stream the DRUP proof instead of reading it into memory
    with open(sys.argv[4], 'wb') as fh: shutil.copyfileobj(S.prfile, fh, 1 << 24)
