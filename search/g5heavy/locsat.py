"""General local SAT relaxation for minimal counterexamples to S_D (girth >= 5, P_{LP}-free, root h with no
induced path on LH vertices starting at h). Lazy girth (C3/C4 added by CEGAR), nested degree slots.
Spec (python file defining):
  LABELLED: list of names; EDGES: fixed edges; NONEDGES: fixed non-edges;
  ONLY: dict v -> set of allowed neighbours (exact neighbourhood), optional
  MINDEG: dict v -> min degree (labelled); SLOTDEPTH: dict v -> depth of slot tree (0: slots are leaves)
  SLOTMIN: min degree imposed on designated slot vertices (default 4)
  LP, LH
Soundness: every real configuration maps to a model by greedy neighbour choice (BFS over designated vertices)."""
import sys, itertools, time, os, json
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

spec = {}
exec(open(sys.argv[1]).read(), spec)
KBLOCK = int(sys.argv[2]) if len(sys.argv) > 2 else 40
MAXIT = int(sys.argv[3]) if len(sys.argv) > 3 else 10**7
LP, LH = spec['LP'], spec['LH']
SLOTMIN = spec.get('SLOTMIN', 4)
names = list(spec['LABELLED'])
fixedadj = {v: set() for v in names}
for u, v in spec['EDGES']:
    fixedadj[u].add(v); fixedadj[v].add(u)
owner = {}      # slot -> owner
mindeg = dict(spec['MINDEG'])
def make_slots(v, depth, nslots):
    for a in range(nslots):
        s = f'{v}.{a}'
        names.append(s); owner[s] = v
        if depth > 0:
            mindeg[s] = SLOTMIN
            make_slots(s, depth - 1, SLOTMIN - 1)
for v, d in spec['MINDEG'].items():
    k = d - len(fixedadj[v])
    if k > 0:
        make_slots(v, spec.get('SLOTDEPTH', {}).get(v, 0), k)
N = len(names); idx = {v: i for i, v in enumerate(names)}
pool = IDPool()
def E(a, b):
    if a > b: a, b = b, a
    return pool.id(('e', a, b))
def ACT(a): return pool.id(('a', a))
cl = []
for v in spec['LABELLED']:
    cl.append([ACT(idx[v])])
for u, v in spec['EDGES']:
    cl.append([E(idx[u], idx[v])])
for u, v in spec.get('NONEDGES', []):
    cl.append([-E(idx[u], idx[v])])
for v, allowed in spec.get('ONLY', {}).items():
    for w in names:
        if w != v and w not in allowed:
            cl.append([-E(idx[v], idx[w])])
for s, o in owner.items():
    a = idx[s]
    cl.append([-ACT(a), ACT(idx[o])])
    cl.append([-ACT(a), E(a, idx[o])])
    for b in range(N):
        if b != a: cl.append([ACT(a), -E(a, b)])
for s, o in owner.items():   # order slots of one owner
    i = int(s.rsplit('.', 1)[1])
    if i > 0:
        cl.append([-ACT(idx[s]), ACT(idx[f'{o}.{i-1}'])])
for v, d in mindeg.items():
    a = idx[v]
    lits = [E(a, b) for b in range(N) if b != a]
    if v in spec['LABELLED']:
        cl.extend(CardEnc.atleast(lits=lits, bound=d, vpool=pool, encoding=EncType.seqcounter).clauses)
    else:
        g = [pool.id(('g', a, j)) for j in range(d)]
        for x in g:
            cl.append([x, ACT(a)]); cl.append([-x, -ACT(a)])
        cl.extend(CardEnc.atleast(lits=lits + g, bound=d, vpool=pool, encoding=EncType.seqcounter).clauses)
# distance bounds from the root (sound: real distances satisfy |d(u) - d(v)| <= 1 on edges)
if 'LAYERS' in spec:
    lb, ub = {}, {}
    for v in spec['LABELLED']:
        if v in spec['LAYERS']: lb[v] = ub[v] = spec['LAYERS'][v]
        else: lb[v], ub[v] = 1, 10**6
    for v, b in spec.get('LB', {}).items():
        if v in lb: lb[v] = max(lb[v], b)
    for v, b in spec.get('UB', {}).items():
        if v in ub: ub[v] = min(ub[v], b)
    for s in names:
        if s in owner:
            o = owner[s]; lb[s] = max(1, lb[o] - 1, spec.get('LB', {}).get(s, 1)); ub[s] = min(ub[o] + 1, spec.get('UB', {}).get(s, 10**6))
    for a in range(N):
        for b in range(a + 1, N):
            u, v = names[a], names[b]
            if lb[u] > ub[v] + 1 or lb[v] > ub[u] + 1:
                cl.append([-E(a, b)])
# dynamic distance (order encoding): G(v, k) = [dist(h, v) >= k]; edges are 1-Lipschitz. Sound for real distances.
if 'LAYERS' in spec:
    K = spec.get('KMAX', 8)
    def G(a, k): return pool.id(('d', a, k))
    for a in range(N):
        v = names[a]
        for k in range(2, K + 1): cl.append([-G(a, k), G(a, k - 1)])
        if v == 'h': cl.append([-G(a, 1)])
        else: cl.append([G(a, 1)])
        if v in spec['LAYERS']:
            d = spec['LAYERS'][v]
            if d >= 1: cl.append([G(a, d)])
            if d + 1 <= K: cl.append([-G(a, d + 1)])
        if v in spec.get('LB', {}) and spec['LB'][v] <= K: cl.append([G(a, spec['LB'][v])])
        if v in spec.get('UB', {}) and spec['UB'][v] + 1 <= K: cl.append([-G(a, spec['UB'][v] + 1)])
    for a in range(N):
        for b in range(N):
            if a != b:
                for k in range(2, K + 1): cl.append([-E(a, b), -G(a, k), G(b, k - 1)])
print('vertices', N, 'clauses', len(cl), flush=True)
S = Cadical153(bootstrap_with=cl)
BLOCKED = []; CYC = []; CYCSET = set()
def paths(adj, act, L, start, limit, out):
    starts = [start] if start is not None else [v for v in range(N) if act[v]]
    for s0 in starts:
        path = [s0]; on = {s0}
        def rec():
            if len(out) >= limit: return
            if len(path) == L:
                if start is not None or path[0] < path[-1]: out.append(list(path))
                return
            for w in adj[path[-1]]:
                if w in on or any(w in adj[u] for u in path[:-1]): continue
                path.append(w); on.add(w); rec(); path.pop(); on.discard(w)
        rec()
        if len(out) >= limit: return
# symmetry images of blocking clauses. Every path clause is valid for ANY vertex sequence (the model forbids induced
# LP-paths everywhere and induced LH-paths from h), so images are always sound; generators only matter for usefulness.
import random
random.seed(1)
NIMG = int(os.environ.get('NIMG', '0'))
gens = []
def rename_fn(mp):
    def f(v):
        head, dot, tail = v.partition('.')
        return mp.get(head, head) + dot + tail
    return f
for mp in spec.get('SYMGEN', []):
    gens.append(rename_fn(mp))
kids = {}
for sl, o in owner.items(): kids.setdefault(o, []).append(sl)
def swap_fn(o, i, j):
    pi, pj = f'{o}.{i}', f'{o}.{j}'
    def f(v):
        if v == pi or v.startswith(pi + '.'): return pj + v[len(pi):]
        if v == pj or v.startswith(pj + '.'): return pi + v[len(pj):]
        return v
    return f
for o, ks in kids.items():
    for i in range(len(ks) - 1):
        gens.append(swap_fn(o, i, i + 1))
def images(P):
    out = {tuple(P)}; frontier = [tuple(P)]; tries = 0
    while len(out) < NIMG and tries < NIMG * 4:
        tries += 1
        Q = random.choice(list(out)); g = random.choice(gens)
        R = tuple(g(v) for v in Q)
        if all(v in idx for v in R): out.add(R)
    return out
t0 = time.time(); it = 0
while True:
    it += 1
    if not S.solve():
        print('UNSAT after', it, 'iterations', round(time.time() - t0, 1), 's', flush=True)
        if os.environ.get('PATHS_OUT'):
            json.dump({'spec': sys.argv[1], 'names': names, 'paths': BLOCKED, 'cycles': CYC}, open(os.environ['PATHS_OUT'], 'w'))
        break
    m = set(l for l in S.get_model() if l > 0)
    act = [ACT(v) in m for v in range(N)]
    adj = [set() for _ in range(N)]
    for a in range(N):
        for b in range(a + 1, N):
            if E(a, b) in m: adj[a].add(b); adj[b].add(a)
    added = 0
    # lazy girth
    for a in range(N):
        if added > 20000: break
        for b in adj[a]:
            if b < a: continue
            for c in adj[b]:
                if c == a: continue
                if c in adj[a] and c > b:
                    S.add_clause([-E(a, b), -E(b, c), -E(a, c)]); added += 1
                    if os.environ.get('PATHS_OUT') and (a, b, c) not in CYCSET: CYCSET.add((a, b, c)); CYC.append([a, b, c])
                for d in adj[c]:
                    if d != b and d != a and d in adj[a] and min(a, b, c, d) == a and b < d:
                        S.add_clause([-E(a, b), -E(b, c), -E(c, d), -E(d, a)]); added += 1
                        if os.environ.get('PATHS_OUT') and (a, b, c, d) not in CYCSET: CYCSET.add((a, b, c, d)); CYC.append([a, b, c, d])
    if added == 0:
        P = []
        paths(adj, act, LH, idx['h'], KBLOCK, P)
        Q = []
        paths(adj, act, LP, None, KBLOCK, Q)
        PP = []
        for p in P + Q:
            for R in (images([names[v] for v in p]) if NIMG and gens else [tuple(names[v] for v in p)]):
                PP.append([idx[v] for v in R])
        for p in PP:
            if os.environ.get('PATHS_OUT'): BLOCKED.append([names[v] for v in p])
            c = [-E(p[i], p[i + 1]) for i in range(len(p) - 1)]
            c += [E(p[i], p[j]) for i in range(len(p)) for j in range(i + 2, len(p))]
            S.add_clause(c); added += 1
    if added == 0:
        print('SAT at iteration', it, flush=True)
        for a in range(N):
            if act[a]: print(names[a], sorted(names[b] for b in adj[a]))
        break
    if it % 500 == 0: print('it', it, round(time.time() - t0, 1), 's', flush=True)
    if it >= MAXIT: print('stopped', it); break
