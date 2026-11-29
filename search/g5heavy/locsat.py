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
print('vertices', N, 'clauses', len(cl), flush=True)
S = Cadical153(bootstrap_with=cl)
BLOCKED = []; CYC = []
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
        for b in adj[a]:
            if b < a: continue
            for c in adj[b]:
                if c == a: continue
                if c in adj[a] and c > b:
                    S.add_clause([-E(a, b), -E(b, c), -E(a, c)]); CYC.append([a, b, c]); added += 1
                for d in adj[c]:
                    if d != b and d != a and d in adj[a] and min(a, b, c, d) == a and b < d:
                        S.add_clause([-E(a, b), -E(b, c), -E(c, d), -E(d, a)]); CYC.append([a, b, c, d]); added += 1
    if added == 0:
        P = []
        paths(adj, act, LH, idx['h'], KBLOCK, P)
        Q = []
        paths(adj, act, LP, None, KBLOCK, Q)
        for p in P + Q:
            BLOCKED.append([names[v] for v in p])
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
