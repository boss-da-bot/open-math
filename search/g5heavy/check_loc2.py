import os
"""Independent checker for locsat.py certificates (PATHS_OUT json). Rebuilds the model from the spec with its own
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
if sp.get('PARENTS'):   # E2 balls: extra parent slot v.p for every vertex that may sit at distance 2
    for v in list(V):
        if v == 'h' or v in sp.get('NOPARENT', ()) or sp.get('LAYERS', {}).get(v) == 1: continue
        V.append(v + '.p'); par[v + '.p'] = v
CHV = set()
for v, L in sp.get('PCHAIN', {}).items():   # parent chain v.p, v.p.p, ... witnessing d(v) <= L + 1
    CHV.add(v); u = v
    for _ in range(L):
        V.append(u + '.p'); par[u + '.p'] = u; CHV.add(u + '.p'); u = u + '.p'
if 'UBALL' in sp:
    sp.setdefault('UB', {})
    for v in V: sp['UB'].setdefault(v, sp['UBALL'])
pool = IDPool()
def e(u, v): return pool.id(('E',) + tuple(sorted((u, v))))
def act(v): return pool.id(('A', v))
F = [[act(v)] for v in sp['LABELLED']]
CARD = set()   # indices of cardinality clauses (auxiliary variables)
F += [[e(u, v)] for u, v in sp['EDGES']] + [[-e(u, v)] for u, v in sp.get('NONEDGES', [])]
for v, al in sp.get('ONLY', {}).items():
    F += [[-e(v, w)] for w in V if w != v and w not in al]
for s, o in par.items():
    F.append([-act(s), act(o)]); F.append([-act(s), e(s, o)])
    F += [[act(s), -e(s, w)] for w in V if w != s]
    i = int(s.rsplit('.', 1)[1]) if not s.endswith('.p') else 0
    if i > 0 and not sp.get('SB'): F.append([-act(s), act(o + '.' + str(i - 1))])
for v, d in md.items():
    lits = [e(v, w) for w in V if w != v]
    if v not in sp['LABELLED']:
        g = [pool.id(('G', v, j)) for j in range(d)]
        for x in g: F += [[x, act(v)], [-x, -act(v)]]
        lits = lits + g
    cc = CardEnc.atleast(lits=lits, bound=d, vpool=pool, encoding=EncType.totalizer).clauses
    CARD.update(range(len(F), len(F) + len(cc))); F += cc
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
if sp.get('PARENTS'):   # claimed distance 1 => edge to h; claimed distance 2 => a neighbour at claimed distance 1
    for v in V:
        if v == 'h': continue
        G0 = [] if v in sp['LABELLED'] else [-act(v)]
        F.append(G0 + [dg(v, 2), e(v, 'h')])
        ys = []
        for w in V:
            if w in (v, 'h'): continue
            y = pool.id(('PAR', v, w)); ys.append(y); F += [[-y, e(v, w)], [-y, -dg(w, 2)]]
        F.append(G0 + [-dg(v, 2), dg(v, 3)] + ys)
if CHV:   # parent chains: d(v) <= 1 => edge to h; d(v) = d in [2, K) => a neighbour w with d(w) <= d - 1
    for v in CHV:
        G0 = [] if v in sp['LABELLED'] else [-act(v)]
        F.append(G0 + [dg(v, 2), e(v, 'h')])
        for d in range(2, K):
            ys = []
            for w in V:
                if w in (v, 'h'): continue
                y = pool.id(('CHP', v, w, d)); ys.append(y); F += [[-y, e(v, w)], [-y, -dg(w, d)]]
            F.append(G0 + [-dg(v, d), dg(v, d + 1)] + ys)
# ---- symmetry breaking (SB = True), checked here by brute force: every generator pi (a vertex permutation fixing h)
# must map the non-cardinality part of F onto itself literally (variables are keyed by vertex names) and preserve the
# degree bounds md; the lazy girth/path clause families are invariant under any permutation fixing h. Then the
# lex-leader constraints  x >=_lex pi(x)  on the edge variables (one fixed order for all generators) keep at least one
# model in every orbit, so UNSAT of F + SB + (valid) path clauses still refutes every real configuration.
if sp.get('SB'):
    def ren(m):   # prefix renaming: a slot subtree moves with its root
        def f(v):
            for a, b in m.items():
                if v == a or v.startswith(a + '.'): return b + v[len(a):]
            return v
        return {v: f(v) for v in V}
    gens = []
    kids = {}
    for s_ in par:
        if not s_.endswith('.p'): kids.setdefault(par[s_], []).append(s_)
    for o, ks in kids.items():
        ks.sort(key=lambda t: int(t.rsplit('.', 1)[1]))
        gens += [ren({a: b, b: a}) for a, b in zip(ks, ks[1:])]
    gens += [ren(g) for g in sp.get('SYMGEN', [])]
    def key(l):
        o = pool.obj(abs(l)); return o if l > 0 else ('-',) + o
    base = set(frozenset(key(l) for l in c) for i, c in enumerate(F) if i not in CARD)
    def mapkey(k, p):
        neg = k[0] == '-'; k = k[1:] if neg else k
        t = k[0]
        if t == 'E': k = ('E',) + tuple(sorted((p[k[1]], p[k[2]])))
        elif t in ('A',): k = (t, p[k[1]])
        elif t in ('G', 'D'): k = (t, p[k[1]], k[2])
        elif t == 'PAR': k = (t, p[k[1]], p[k[2]])
        elif t == 'CHP': k = (t, p[k[1]], p[k[2]], k[3])
        else: raise ValueError(k)
        return ('-',) + k if neg else k
    good = []
    for p in gens:
        ok = sorted(p.values()) == sorted(V) and p['h'] == 'h' and all(md.get(p[v]) == md.get(v) for v in V)
        ok = ok and set(frozenset(mapkey(k, p) for k in c) for c in base) == base
        if ok: good.append(p)
    print('SB generators', len(gens), 'verified', len(good), flush=True)
    assert len(good) == len(gens), 'a declared symmetry is not a symmetry of the checker CNF'
    def vkey(v):   # canonical vertex order, same convention as export_model.py (labelled-root position, slot path, p = -1)
        parts = v.split('.')
        return [sp['LABELLED'].index(parts[0])] + [(-1 if x == 'p' else int(x)) for x in parts[1:]]
    Vs = sorted(V, key=lambda v: (vkey(v)[0], vkey(v)[1:]))
    pairs = [(Vs[i], Vs[j]) for i in range(len(Vs)) for j in range(i + 1, len(Vs))]
    for gi, p in enumerate(good):
        X = [(u, w) for u, w in pairs if {p[u], p[w]} != {u, w}]
        prev = None
        for t, (u, w) in enumerate(X):
            a, b = e(u, w), e(p[u], p[w])
            hyp = [] if prev is None else [-prev]
            F.append(hyp + [a, -b])                    # equal so far => a >= b
            if t < len(X) - 1:
                q = pool.id(('LEX', gi, t))
                F.append(hyp + [-a, -b, q]); F.append(hyp + [a, b, q]); prev = q
# ---- locsat2 certificates: eager triangles, C4 lines, short path clauses ----
import itertools
Vset = set(V)
if not sp.get('LAZYTRI'):
    for a, b, c in itertools.combinations(V, 3):
        F.append([-e(a, b), -e(b, c), -e(a, c)])
never = set(-c[0] for c in F if len(c) == 1 and c[0] < 0)
nP = nC = 0
for line in open(BLKF):
    w = line.split()
    if not w: continue
    P = w[1:]
    assert all(v in Vset for v in P) and len(set(P)) == len(P), line
    if w[0] == 'T':   # triangle (girth >= 5), logged by pathprop under LAZYTRI
        assert len(P) == 3
        F.append([-e(P[0], P[1]), -e(P[1], P[2]), -e(P[0], P[2])]); continue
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
