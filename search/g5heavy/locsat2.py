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
# ---- locsat2 additions: eager triangles, short path clauses, persistent blocking file, stats ----
# Short path clause: for an induced-path pattern P, the clause "some path edge missing or some chord present"
# loses the chords (i, i+2), (i, i+3) (impossible in a girth-5 graph when the path edges are present) and the
# chords fixed false by unit clauses. Valid in every girth-5 graph satisfying the base, hence sound.
import itertools
for a, b, c in itertools.combinations(range(N), 3):
    cl.append([-E(a, b), -E(b, c), -E(a, c)])
# Lex-leader symmetry breaking on groups of leaf slots of one owner (LEXSB=1). The slots of such a group are
# interchangeable (same owner, same constraints); for every pair i < j in the group we impose
# row(i) <=lex row(j) over all vertices except i, j (Codish-Miller-Prosser-Stuckey sb_l, which only uses that the
# transposition (i j) is a symmetry). The activation-order clauses of these groups are removed (they would be a
# second, possibly incompatible, symmetry break).
LEXSB = os.environ.get('LEXSB') == '1'
if LEXSB:
    groups = {}
    for sl, o in owner.items():
        groups.setdefault(o, []).append(idx[sl])
    leafgroups = [sorted(g) for o, g in groups.items() if all(names[v] not in mindeg for v in g) and len(g) > 1]
    drop = set()
    for g in leafgroups:
        for v in g:
            i = int(names[v].rsplit('.', 1)[1])
            if i > 0:
                drop.add((-ACT(v), ACT(idx[names[v].rsplit('.', 1)[0] + '.' + str(i - 1)])))
    cl = [c for c in cl if not (len(c) == 2 and (c[0], c[1]) in drop)]
    nlex = 0
    for g in leafgroups:
        for i, j in itertools.combinations(g, 2):
            cols = [c for c in range(N) if c != i and c != j]
            q = pool.id(('lexq', i, j, -1)); cl.append([q])
            for t, c in enumerate(cols):
                x, y = E(i, c), E(j, c)
                qn = pool.id(('lexq', i, j, t))
                cl.append([-q, -x, y]); cl.append([-q, x, y, qn]); cl.append([-q, -x, -y, qn])
                q = qn
            nlex += 1
    print('lex-leader pairs', nlex, 'groups', len(leafgroups), flush=True)
never = set()
for c in cl:
    if len(c) == 1 and c[0] < 0: never.add(-c[0])
print('vertices', N, 'base clauses', len(cl), 'static non-edges', len(never), flush=True)
S = Cadical153(bootstrap_with=cl)
BLK = os.environ.get('BLK', sys.argv[1].replace('.py', '.blk'))
def short_clause(p):
    c = [-E(p[i], p[i + 1]) for i in range(len(p) - 1)]
    for i in range(len(p)):
        for j in range(i + 4, len(p)):
            v = E(p[i], p[j])
            if v not in never: c.append(v)
    return c
nload = 0
if os.path.exists(BLK):
    for line in open(BLK):
        w = line.split()
        if not w: continue
        try: vs = [idx[x] for x in w[1:]]
        except KeyError: continue
        if w[0] == 'P': S.add_clause(short_clause(vs)); nload += 1
        elif w[0] == 'C': S.add_clause([-E(vs[i], vs[(i + 1) % 4]) for i in range(4)]); nload += 1
print('loaded', nload, 'clauses from', BLK, flush=True)
fout = open(BLK, 'a')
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
t0 = time.time(); it = 0; nP = 0; nC = 0; hist = []
while True:
    it += 1
    if not S.solve():
        print('UNSAT after', it, 'rounds', round(time.time() - t0, 1), 's; blocking file', BLK, flush=True)
        fout.close(); break
    m = set(l for l in S.get_model() if l > 0)
    act = [ACT(v) in m for v in range(N)]
    adj = [set() for _ in range(N)]
    for a in range(N):
        for b in range(a + 1, N):
            if E(a, b) in m: adj[a].add(b); adj[b].add(a)
    added = 0
    for a in range(N):
        if added > 20000: break
        for b in adj[a]:
            if b < a: continue
            for c in adj[b]:
                if c == a: continue
                for d in adj[c]:
                    if d != b and d != a and d in adj[a] and min(a, b, c, d) == a and b < d:
                        S.add_clause([-E(a, b), -E(b, c), -E(c, d), -E(d, a)]); added += 1; nC += 1
                        fout.write(f'C {names[a]} {names[b]} {names[c]} {names[d]}\n')
    if added == 0:
        P = []; paths(adj, act, LH, idx['h'], KBLOCK, P)
        Q = []; paths(adj, act, LP, None, KBLOCK, Q)
        for p in P + Q:
            S.add_clause(short_clause(p)); added += 1; nP += 1
            fout.write('P ' + ' '.join(names[v] for v in p) + '\n')
        hist.append(len(P) + len(Q))
    fout.flush()
    if added == 0:
        print('SAT at round', it, flush=True)
        with open(sys.argv[1].replace('.py', '.sat'), 'w') as fh:
            for a in range(N):
                if act[a]: fh.write(names[a] + ' ' + ' '.join(sorted(names[b] for b in adj[a])) + '\n')
        break
    if it % 200 == 0:
        h = hist[-200:]
        print('round', it, round(time.time() - t0, 1), 's paths', nP, 'c4', nC,
              'recent paths/round', round(sum(h) / max(1, len(h)), 1), 'min', min(h) if h else '-', flush=True)
    if it >= MAXIT: print('stopped', it); break
