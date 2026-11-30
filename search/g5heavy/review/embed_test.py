"""Real-graph soundness test for the S8 local encodings (review, 2026-11-30).
Builds a random genuine graph G (girth >= 5, min degree >= 4, h of degree >= 8) that contains the spec's labelled
configuration with the exact layers the spec claims, maps the model onto G exactly as the soundness argument does
(labelled vertices = themselves, degree slots filled greedily by not-yet-chosen neighbours, parent chains follow real
parents), and asks whether the checker's CNF minus the path clauses is satisfiable under that assignment.
SAT  => no constraint of the encoding (degrees, slots, layers, distance order, parent chains, triangles, C4 lines)
        excludes a real configuration, i.e. no over-constraining is visible on this G.
Every path clause the assignment falsifies is reported: each one is a genuine induced P10 / 9-path from h in G
(G is random, so it is not a counterexample; these clauses are exactly what the UNSAT proof uses).
usage: python3 embed_test.py ../split/spec_X.py checker.py blk seed [mutate]"""
import sys, os, random, collections
from pysat.solvers import Cadical153
specf, checker, blkf, seed = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
mutate = sys.argv[5] if len(sys.argv) > 5 else ''
random.seed(seed)
sp = {}; exec(open(specf).read(), sp)
LAB = list(sp['LABELLED']); LAY = sp.get('LAYERS', {}); LB = sp.get('LB', {}); UB = sp.get('UB', {})
ONLY = sp.get('ONLY', {})
DMIN = sp.get('SLOTMIN', 4); HDEG = sp.get('LH', 9) - 1   # k = 8: 4, 8; k = 9: 5, 9
adj = collections.defaultdict(set); nv = [0]
def new():
    nv[0] += 1; v = ('n', nv[0]); adj[v]; return v
def add(a, b): adj[a].add(b); adj[b].add(a)
for v in LAB: adj[v]
for a, b in sp['EDGES']: add(a, b)
def bfs(src, cap=None):
    d = {src: 0}; q = collections.deque([src])
    while q:
        x = q.popleft()
        if cap is not None and d[x] >= cap: continue
        for y in adj[x]:
            if y not in d: d[y] = d[x] + 1; q.append(y)
    return d
def want(v):
    if v in LAY: return LAY[v], LAY[v]
    return LB.get(v, 1), UB.get(v, 10**6)
# skeleton: give every labelled vertex a real route to h of the right length
for v in sorted(LAB, key=lambda v: want(v)[1]):
    if v == 'h': continue
    lo, hi = want(v); d = bfs('h').get(v)
    if d is None or d > hi:
        tgt = hi if hi < 10**6 else lo
        prev = 'h'
        for i in range(tgt - 1):
            n = new(); add(prev, n); prev = n
        add(prev, v)
def layers_ok(dist):
    for v in LAB:
        lo, hi = want(v); d = dist.get(v)
        if v == 'h': continue
        if d is None or d < lo or d > hi: return False
    return True
def girth5():
    for a in list(adj):
        d = bfs(a, 2)
        for b in adj[a]:
            for c in adj[a]:
                if b != c and (c in adj[b]): return False
        # C4: two distinct common neighbours of a and a vertex at distance 2
        cnt = collections.Counter(y for b in adj[a] for y in adj[b] if y != a)
        if any(c >= 2 for c in cnt.values()): return False
    return True
dist = bfs('h')
assert layers_ok(dist), ('skeleton layers', {v: dist.get(v) for v in LAB})
assert girth5(), 'skeleton girth'
target = lambda v: HDEG if v == 'h' else max(DMIN, sp['MINDEG'].get(v, DMIN))
# phase A: random extra edges inside the core (girth kept, layers kept, ONLY respected)
core = list(adj)
for _ in range(400):
    a, b = random.sample(core, 2)
    if a in ONLY or b in ONLY or b in bfs(a, 3): continue
    da, db = dist.get(a), dist.get(b)
    if da is None or db is None or abs(da - db) > 1: continue
    add(a, b)
# phase B: every vertex still below its degree target gets bridges to fresh copies of a 4-regular girth-5 gadget
def gadget(n=40 if DMIN == 4 else 90):
    while True:
        g = collections.defaultdict(set)
        for _ in range(4000):
            lowg = [v for v in range(n) if len(g[v]) < DMIN]
            if not lowg: return g
            v = random.choice(lowg)
            d = {v: 0}; q = [v]
            for x in q:
                if d[x] < 3:
                    for y in g[x]:
                        if y not in d: d[y] = d[x] + 1; q.append(y)
            c = [w for w in lowg if w not in d]
            if not c: break
            w = random.choice(c); g[v].add(w); g[w].add(v)
G0 = gadget()
def attach(v):
    m = {i: new() for i in range(len(G0))}
    for i in G0:
        for j in G0[i]: add(m[i], m[j])
    add(v, m[0])
for v in core:
    if v in ONLY: continue
    while len(adj[v]) < target(v): attach(v)
dist = bfs('h')
assert layers_ok(dist), 'layers changed'
assert girth5(), 'girth'
assert all(len(adj[v]) >= DMIN for v in adj if v not in ONLY) and len(adj['h']) >= HDEG
for v, al in ONLY.items(): assert adj[v] == set(al), ('ONLY', v)
print('G:', len(adj), 'vertices, girth >= 5, min degree', min(len(a) for a in adj.values()), 'deg h', len(adj['h']))
# ---- run the checker code to get F, V, pool (no solving)
os.environ['NOSOLVE'] = '1'
ns = {'__name__': 'chk'}
sys.argv = [checker, specf, blkf, '/tmp/embed_test.cnf', '/tmp/embed_test.x']
src = open(checker).read()
try: exec(compile(src, checker, 'exec'), ns)
except SystemExit: pass
F, V, pool, par = ns['F'], ns['V'], ns['pool'], ns['par']
CH = ns.get('CH', {}); K = sp.get('KMAX', 8)
# ---- the soundness mapping
real = {v: v for v in LAB}; chosen = set(LAB)
for v, c in sp.get('PARENTED', {}).items():      # chains follow real parents until a chosen vertex is the parent
    cur, name = v, v
    for i in range(1, c + 1):
        d = dist[real[name]]
        if d <= 1 or any(dist.get(w) == d - 1 for w in adj[real[name]] if w in chosen): break
        w = random.choice([w for w in adj[real[name]] if dist.get(w) == d - 1])
        name = v + '^' * i; real[name] = w; chosen.add(w)
slots = collections.defaultdict(list)
for s in par: slots[par[s]].append(s)
for o in slots: slots[o].sort(key=lambda s: int(s.rsplit('.', 1)[1]))
md = ns['md']
queue = [v for v in LAB if v in md] ; qi = 0
while qi < len(queue):
    o = queue[qi]; qi += 1
    if o not in real: continue
    ro = real[o]; have = sum(1 for w in adj[ro] if w in chosen)
    for s in slots.get(o, []):
        if have >= md[o]: break
        free = [w for w in adj[ro] if w not in chosen]
        w = random.choice(free); real[s] = w; chosen.add(w); have += 1
        queue.append(s)
inv = {}
for k, w in real.items(): assert w not in inv, 'two names for one vertex'; inv[w] = k
assume = []
for v in V:
    assume.append(pool.id(('A', v)) if v in real else -pool.id(('A', v)))
for i, a in enumerate(V):
    for b in V[i + 1:]:
        x = pool.id(('E',) + tuple(sorted((a, b))))
        assume.append(x if (a in real and b in real and real[b] in adj[real[a]]) else -x)
for v in V:
    if v in real:
        for k in range(1, K + 1):
            x = pool.id(('D', v, k)); assume.append(x if dist[real[v]] >= k else -x)
assume = [a for a in assume if abs(a) <= pool.top]
# split path clauses (the long clauses added for 'P' lines) from the rest
pathcl = set()
for line in open(blkf):
    w = line.split()
    if w and w[0] == 'P':
        P = w[1:]; e = lambda a, b: pool.id(('E',) + tuple(sorted((a, b))))
        pathcl.add(tuple(sorted([-e(P[i], P[i + 1]) for i in range(len(P) - 1)])))
rest, paths = [], []
for c in F:
    neg = tuple(sorted(l for l in c if l < 0))
    (paths if (len(neg) >= 8 and neg in pathcl) else rest).append(c)
if mutate == 'edge_ht':
    rest.append([pool.id(('E', 'h', 't'))])          # deliberately wrong clause: must be detected
if mutate == 'deg5':
    from pysat.card import CardEnc, EncType
    o = [v for v in LAB if v in md][0]
    rest += CardEnc.atleast(lits=[pool.id(('E',) + tuple(sorted((o, w)))) for w in V if w != o], bound=len(adj[o]) + 1,
                            vpool=pool, encoding=EncType.totalizer).clauses
S = Cadical153(bootstrap_with=rest)
ok = S.solve(assumptions=assume)
val = set(a for a in assume)
fals = sum(1 for c in paths if not any(l in val for l in c))
print('spec', os.path.basename(specf), 'model vertices', len(V), 'mapped', len(real), 'clauses', len(rest), '+', len(paths), 'path')
print('RESULT', 'SAT (real configuration accepted)' if ok else 'UNSAT (OVER-CONSTRAINED: real configuration rejected)',
      '| path clauses falsified by G (genuine induced long paths in this random G):', fals, '| mutate:', mutate or 'none')
