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
from pysat.solvers import Cadical153, Cadical195
from pysat.engines import Propagator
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
# ---- locprop: IPASIR-UP propagator. Detects, on PARTIAL assignments, a C4 of true edges or an induced path
# (LP vertices anywhere, LH vertices from h) whose path edges are true and whose chords at path distance >= 4 are
# all false (distance-2/3 chords are excluded by girth). It then adds the corresponding clause (valid in every
# girth-5 graph with no induced P_LP and no induced LH-path from h). Every added clause is logged to the BLK file
# in the locsat2 format, so check_loc2.py re-verifies the UNSAT with Glucose4 + DRUP + drat-trim.
import itertools
for a, b, c in itertools.combinations(range(N), 3):
    cl.append([-E(a, b), -E(b, c), -E(a, c)])
never = set()
for c in cl:
    if len(c) == 1 and c[0] < 0: never.add(-c[0])
print('vertices', N, 'base clauses', len(cl), flush=True)
BLK = os.environ.get('BLK', sys.argv[1].replace('.py', '.pblk'))
evar = {}
for a in range(N):
    for b in range(a + 1, N):
        evar[E(a, b)] = (a, b)
def short_clause(p):
    c = [-E(p[i], p[i + 1]) for i in range(len(p) - 1)]
    for i in range(len(p)):
        for j in range(i + 4, len(p)):
            v = E(p[i], p[j])
            if v not in never: c.append(v)
    return c
class PathProp(Propagator):
    def __init__(self):
        super().__init__()
        self.val = {}                 # var -> True/False
        self.adj = [set() for _ in range(N)]
        self.trail = []; self.lim = []
        self.queue = []; self.dirty = False; self.fixed = set()
        self.nadd = 0; self.ncalls = 0
        self.fout = open(BLK, 'a')
    def on_assignment(self, lit, fixed=False):
        v = abs(lit)
        if fixed: self.fixed.add(v)
        if v in self.val: return
        self.val[v] = lit > 0
        self.trail.append(v)
        if lit > 0:
            a, b = evar[v]; self.adj[a].add(b); self.adj[b].add(a)
        self.dirty = True
    def on_new_level(self):
        self.lim.append(len(self.trail))
    def on_backtrack(self, to):
        while len(self.lim) > to:
            k = self.lim.pop()
            while len(self.trail) > k:
                v = self.trail.pop()
                if v in self.fixed: continue
                if self.val.pop(v):
                    a, b = evar[v]; self.adj[a].discard(b); self.adj[b].discard(a)
        self.queue = []
    def isfalse(self, a, b):
        v = E(a, b)
        return v in never or self.val.get(v) is False
    def find(self, L, start):
        adj = self.adj
        starts = [start] if start is not None else range(N)
        for s0 in starts:
            if not adj[s0]: continue
            path = [s0]; on = {s0}
            def rec():
                if len(path) == L: return True
                k = len(path)
                for w in adj[path[-1]]:
                    if w in on: continue
                    ok = True
                    for i in range(k - 3):            # path distance >= 4 to w
                        if not self.isfalse(path[i], w): ok = False; break
                    if not ok: continue
                    path.append(w); on.add(w)
                    if rec(): return True
                    path.pop(); on.discard(w)
                return False
            if rec(): return list(path)
        return None
    def c4(self):
        adj = self.adj
        for a in range(N):
            for b in adj[a]:
                for c in adj[b]:
                    if c == a: continue
                    for d in adj[c]:
                        if d != b and d != a and a in adj[d]:
                            return [a, b, c, d]
        return None
    def search(self):
        q = self.c4()
        if q:
            self.fout.write('C ' + ' '.join(names[v] for v in q) + '\n')
            return [-E(q[i], q[(i + 1) % 4]) for i in range(4)]
        p = self.find(LH, idx['h'])
        if p is None: p = self.find(LP, None)
        if p:
            self.fout.write('P ' + ' '.join(names[v] for v in p) + '\n')
            return short_clause(p)
        return None
    def propagate(self):
        self.ncalls += 1
        if self.dirty and not self.queue:
            self.dirty = False
            c = self.search()
            if c: self.queue.append(c)
        return []
    def provide_reason(self, lit):
        return []
    def check_model(self, model):
        # all observed vars are assigned in a full model; our state mirrors it
        c = self.search()
        if c: self.queue.append(c); return False
        return True
    def has_clause(self):
        return bool(self.queue)
    def add_clause(self):
        self.nadd += 1
        if self.nadd % 2000 == 0:
            self.fout.flush()
            print('external clauses', self.nadd, 'calls', self.ncalls, round(time.time() - t0, 1), 's', flush=True)
        return self.queue.pop()
S = Cadical195(bootstrap_with=cl)
prop = PathProp()
S.connect_propagator(prop)
for v in evar: S.observe(v)
t0 = time.time()
r = S.solve()
prop.fout.close()
print(('SAT' if r else 'UNSAT'), 'external clauses', prop.nadd, round(time.time() - t0, 1), 's; blocking file', BLK, flush=True)
if r:
    m = set(l for l in S.get_model() if l > 0)
    with open(sys.argv[1].replace('.py', '.sat'), 'w') as fh:
        for a in range(N):
            if ACT(a) in m: fh.write(names[a] + ' ' + ' '.join(sorted(names[b] for b in range(N) if b != a and E(a, b) in m)) + '\n')
