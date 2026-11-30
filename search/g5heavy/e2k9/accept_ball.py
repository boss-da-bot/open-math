"""Acceptance test for the E2 ball encodings (export_model.py with UBALL = 2, PARENTS): build a random genuine
rooted ball (girth >= 5, every vertex within distance 2 of h, every N2 vertex with s >= 4, deg h >= 9) containing
the spec's configuration, map the model onto it greedily (labelled = themselves, slots BFS by unchosen
neighbours, parent slots = real parent when not yet chosen), and check the base CNF (everything except the lazily
added path / C4 clauses) is satisfiable under that assignment.  SAT = no over-constraining visible.
usage: python3 accept_ball.py spec.py seed [mutate]"""
import sys, random, collections, os
from pysat.solvers import Cadical153
specf, seed = sys.argv[1], int(sys.argv[2]); mutate = sys.argv[3] if len(sys.argv) > 3 else ''
CHK = os.environ.get('CHECKER')   # path to check_loc2.py: test the checker's CNF instead (path clauses from BLK)
random.seed(seed)
ns = {'__name__': 'em'}; old = sys.argv; sys.argv = ['export_model.py', specf]
os.environ['MODEL_OUT'] = '/tmp/accept_ball.model'
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'export_model.py')).read(), ns); sys.argv = old
sp, names, idx, owner, pool, cl, pslots = ns['spec'], ns['names'], ns['idx'], ns['owner'], ns['pool'], ns['cl'], ns['pslots']
LAB = list(sp['LABELLED']); LAY = sp['LAYERS']; MD = sp['MINDEG']
# ---- build a genuine ball containing the labelled configuration
adj = collections.defaultdict(set)
def add(a, b): adj[a].add(b); adj[b].add(a)
for v in LAB: adj[v]
for a, b in sp['EDGES']: add(a, b)
N1 = [v for v in LAB if LAY.get(v) == 1]; N2 = [v for v in LAB if LAY.get(v) == 2]
par = {}
for v in N2:
    ps = [p for p in adj[v] if LAY.get(p) == 1]
    if ps: par[v] = ps[0]
cnt = [0]
def fresh(t):
    cnt[0] += 1; v = f'{t}{cnt[0]}'; adj[v]; return v
for v in N2:
    if v not in par:
        p = fresh('P'); add('h', p); par[v] = p; add(p, v); N1.append(p)
while len(adj['h']) < 12:
    p = fresh('P'); add('h', p); N1.append(p)
for p in list(N1):                       # every N1 vertex gets >= 4 children
    while sum(1 for c in adj[p] if c != 'h') < 4:
        c = fresh('c'); add(p, c); par[c] = p; N2.append(c)
for _ in range(60):                      # extra N2 vertices
    p = random.choice(N1); c = fresh('c'); add(p, c); par[c] = p; N2.append(c)
def far(a, b):                           # dist(a, b) >= 4 in the whole graph (adding ab keeps girth >= 5)
    d = {a: 0}; q = [a]
    for x in q:
        if d[x] < 3:
            for y in adj[x]:
                if y not in d: d[y] = d[x] + 1; q.append(y)
    return b not in d
s = lambda v: sum(1 for y in adj[v] if y in par)
tgt = {v: max(4, MD.get(v, 0) - 1) for v in N2}
for it in range(200000):
    low = [v for v in N2 if s(v) < tgt[v]]
    if not low: break
    a = random.choice(low); b = random.choice(N2)
    if a != b and (s(b) < tgt[b] + 2 or random.random() < 0.05) and far(a, b) and not (a in LAB and b in LAB): add(a, b)
    if it % 5000 == 4999 and low:         # stuck: add fresh helper vertices
        for _ in range(5):
            p = random.choice(N1); c = fresh('c'); add(p, c); par[c] = p; N2.append(c); tgt[c] = 4
low = [v for v in N2 if s(v) < tgt[v]]
assert not low, f'ball construction stuck ({len(low)} low)'
for a, b in sp.get('NONEDGES', []): assert b not in adj[a]
dist = {'h': 0}
for p in N1: dist[p] = 1
for c in N2: dist[c] = 2
assert all(min(len(adj[v]) for v in [x]) >= 5 for x in N2) and len(adj['h']) >= 9
# ---- greedy mapping
real = {v: v for v in LAB}; chosen = set(LAB)
q = [v for v in LAB]; qi = 0
slots = collections.defaultdict(list)
for sl, o in owner.items():
    if sl not in pslots: slots[o].append(sl)
for o in slots: slots[o].sort(key=lambda x: int(x.rsplit('.', 1)[1]))
mdall = ns['mindeg']
while qi < len(q):
    o = q[qi]; qi += 1
    if o not in real: continue
    ro = real[o]; have = sum(1 for w in adj[ro] if w in chosen)
    for sl in slots.get(o, []):
        if have >= mdall.get(o, 0): break
        free = [w for w in adj[ro] if w not in chosen]
        lo = sp.get('LB', {}).get(sl, 0)
        free = [w for w in free if dist[w] >= lo]
        if not free: break
        w = random.choice(free); real[sl] = w; chosen.add(w); have += 1; q.append(sl)
for pv, o in pslots.items():
    if o in real and real[o] != 'h' and dist[real[o]] == 2 and par[real[o]] not in chosen:
        real[pv] = par[real[o]]; chosen.add(par[real[o]])
inv = {}
for k_, w in real.items(): assert w not in inv, 'two names for one vertex'; inv[w] = k_
E, ACT, G = ns['E'], ns['ACT'], ns['G']; K = sp.get('KMAX', 8); Nn = len(names)
assume = []
for a in range(Nn):
    v = names[a]
    assume.append(ACT(a) if v in real else -ACT(a))
    if v in real:
        for k in range(1, K + 1): assume.append(G(a, k) if dist[real[v]] >= k else -G(a, k))
for a in range(Nn):
    for b in range(a + 1, Nn):
        u, v = names[a], names[b]
        assume.append(E(a, b) if (u in real and v in real and real[v] in adj[real[u]]) else -E(a, b))
extra = []
if mutate == 'edge_hw': extra.append([E(idx['h'], idx[N2[0]])])
if CHK:
    cns = {'__name__': 'chk'}; old = sys.argv
    sys.argv = [CHK, specf, os.environ.get('BLK', '/dev/null'), '/tmp/acc_chk.cnf', '/tmp/acc_chk.x']; os.environ['NOSOLVE'] = '1'
    try: exec(open(CHK).read(), cns)
    except SystemExit: pass
    sys.argv = old; cp = cns['pool']; K2 = cns['sp'].get('KMAX', 8)
    assume = []
    for v in cns['V']:
        assume.append(cp.id(('A', v)) if v in real else -cp.id(('A', v)))
        if v in real:
            for k in range(1, K2 + 1): assume.append(cp.id(('D', v, k)) if dist[real[v]] >= k else -cp.id(('D', v, k)))
    VV = cns['V']
    for i, u in enumerate(VV):
        for v in VV[i + 1:]:
            x = cp.id(('E',) + tuple(sorted((u, v))))
            assume.append(x if (u in real and v in real and real[v] in adj[real[u]]) else -x)
    assume = [a for a in assume if abs(a) <= cp.top]
    F = cns['F']
    if mutate == 'edge_hw': F = F + [[cp.id(('E',) + tuple(sorted(('h', N2[0]))))]]
    S = Cadical153(bootstrap_with=F)
else:
    S = Cadical153(bootstrap_with=cl + extra)
r = S.solve(assumptions=assume)
print('ball', len(adj), 'vertices; mapped', len(real), '; RESULT', 'SAT (accepted)' if r else 'UNSAT (OVER-CONSTRAINED)', '| mutate:', mutate or 'none')
