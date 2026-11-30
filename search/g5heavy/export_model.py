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
pslots = {}
if spec.get('PARENTS'):   # E2 balls: every vertex at distance 2 has a neighbour at distance 1 (its parent), which may be
    # an already chosen vertex or the extra depth-0 slot v.p (sound: greedy mapping assigns the real parent to v.p
    # exactly when it is not chosen yet)
    for v in list(names):
        if v == 'h' or v in spec.get('NOPARENT', ()) or spec.get('LAYERS', {}).get(v) == 1: continue
        p = f'{v}.p'; names.append(p); owner[p] = v; pslots[p] = v
N = len(names); idx = {v: i for i, v in enumerate(names)}
if 'UBALL' in spec:   # every vertex (labelled and slot) has distance <= UBALL from h (e.g. 2 for a radius-2 ball)
    spec.setdefault('UB', {})
    for s in names: spec['UB'].setdefault(s, spec['UBALL'])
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
    if s in pslots: continue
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
if spec.get('PARENTS'):
    hi_ = idx['h']
    for a in range(N):
        if a == hi_: continue
        A = [] if names[a] in spec['LABELLED'] else [-ACT(a)]
        cl.append(A + [G(a, 2), E(a, hi_)])                       # claimed distance 1 => adjacent to h
        ys = []
        for b in range(N):
            if b == a or b == hi_: continue
            y = pool.id(('par', a, b)); ys.append(y)
            cl.append([-y, E(a, b)]); cl.append([-y, -G(b, 2)])
        cl.append(A + [-G(a, 2), G(a, 3)] + ys)                    # claimed distance 2 => a neighbour at distance 1
# export the base model for pathprop (C++): eager triangles; edge-variable map; names
import itertools
for a, b, c in itertools.combinations(range(N), 3):
    cl.append([-E(a, b), -E(b, c), -E(a, c)])
out = sys.argv[1].replace('.py', '.model') if len(sys.argv) < 3 or not sys.argv[2].endswith('.model') else sys.argv[2]
out = os.environ.get('MODEL_OUT', out)
emap = [(a, b, E(a, b)) for a in range(N) for b in range(a + 1, N)]
with open(out, 'w') as fh:
    fh.write(f'{N} {LP} {LH} {idx["h"]} {pool.top} {len(cl)}\n')
    fh.write(' '.join(names) + '\n')
    for a, b, v in emap: fh.write(f'{a} {b} {v}\n')
    for c in cl: fh.write(' '.join(map(str, c)) + ' 0\n')
print('wrote', out, 'N', N, 'vars', pool.top, 'clauses', len(cl))
