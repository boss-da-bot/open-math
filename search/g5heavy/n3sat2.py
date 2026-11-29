"""Local SAT relaxation: can a heavy root h (L(h) <= 7) in a P9-free girth-5 graph have an N3 vertex t
with >= 3 up-neighbours, when the designated vertices around t have degree >= 4?
Sound relaxation of the G5 minimal counterexample (see README.md). CEGAR on induced 8-paths from h and 9-paths."""
import sys, itertools, time, os
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

SLOTS_X = int(sys.argv[1]) if len(sys.argv) > 1 else 2
SLOTS_S = int(sys.argv[2]) if len(sys.argv) > 2 else 3
SLOTS_F = int(sys.argv[3]) if len(sys.argv) > 3 else 3
NSIB = int(sys.argv[4]) if len(sys.argv) > 4 else 2
MAXIT = int(sys.argv[5]) if len(sys.argv) > 5 else 200000
NEXTRA = int(sys.argv[6]) if len(sys.argv) > 6 else 0   # extra N1 vertices q1.. (h has degree >= 7)
SLOTS_Q = int(sys.argv[7]) if len(sys.argv) > 7 else 3
KBLOCK = int(sys.argv[8]) if len(sys.argv) > 8 else 40  # paths blocked per iteration
LP = int(os.environ.get('LP', '9'))  # forbidden induced path order
LH = LP - 1                          # forbidden induced path order from h

names = ['h', 'p1', 'p2', 'p3', 'x1', 'x2', 'x3', 't', 'f']
for i in range(1, 4):
    for j in range(1, NSIB + 1):
        names.append(f's{i}{j}')
for j in range(1, NEXTRA + 1):
    names.append(f'q{j}')
designated = {}  # vertex -> number of slots
for j in range(1, NEXTRA + 1):
    designated[f'q{j}'] = SLOTS_Q
for i in range(1, 4):
    designated[f'x{i}'] = SLOTS_X
    for j in range(1, NSIB + 1):
        designated[f's{i}{j}'] = SLOTS_S
designated['f'] = SLOTS_F
slot_owner = {}
for v, k in designated.items():
    for a in range(k):
        nm = f'a_{v}_{a}'
        names.append(nm)
        slot_owner[nm] = v
N = len(names)
idx = {nm: i for i, nm in enumerate(names)}
pool = IDPool()
def E(u, v):
    if u > v: u, v = v, u
    return pool.id(('e', u, v))
def ACT(v):
    return pool.id(('act', v))
cl = []
fixed_true = set()
def edge_fixed(a, b, val):
    cl.append([E(idx[a], idx[b])] if val else [-E(idx[a], idx[b])])
# labelled skeleton
for i in range(1, 4):
    edge_fixed('h', f'p{i}', True)
    edge_fixed(f'p{i}', f'x{i}', True)
    edge_fixed('t', f'x{i}', True)
    for j in range(1, NSIB + 1):
        edge_fixed(f'p{i}', f's{i}{j}', True)
edge_fixed('t', 'f', True)
for j in range(1, NEXTRA + 1):
    edge_fixed('h', f'q{j}', True)
labelled = [v for v in names if not v.startswith('a_')]
for v in labelled:
    cl.append([ACT(idx[v])])
# t has degree exactly 4: no other edges at t
for v in names:
    if v not in ('x1', 'x2', 'x3', 'f', 't'):
        cl.append([-E(idx['t'], idx[v])])
# layer: x_i, f, s_ij, t not adjacent to h (x,s: triangle anyway); t's neighbours not adjacent to h
for v in ['x1', 'x2', 'x3', 'f', 't']:
    cl.append([-E(idx['h'], idx[v])])
# p's children: N1 vertices pairwise nonadjacent is implied by girth (triangle with h)
# slots: inactive => no edges; active => adjacent to owner
for nm, own in slot_owner.items():
    a = idx[nm]
    cl.append([-ACT(a), E(a, idx[own])])
    for b in range(N):
        if b != a:
            cl.append([ACT(a), -E(a, b)])
# symmetry: slots of one owner activated in order
for v, k in designated.items():
    for s in range(k - 1):
        cl.append([-ACT(idx[f'a_{v}_{s+1}']), ACT(idx[f'a_{v}_{s}'])])
# girth >= 5: no triangles, no C4
for a, b, c in itertools.combinations(range(N), 3):
    cl.append([-E(a, b), -E(b, c), -E(a, c)])
for a, b, c, d in itertools.combinations(range(N), 4):
    for (w, x, y, z) in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
        cl.append([-E(w, x), -E(x, y), -E(y, z), -E(z, w)])
# degree >= 4 for designated and p_i (p_i: h + x_i + siblings already >= 4 when NSIB >= 2)
for v in list(designated) + ['t']:
    lits = [E(idx[v], b) for b in range(N) if b != idx[v]]
    enc = CardEnc.atleast(lits=lits, bound=4, vpool=pool, encoding=EncType.seqcounter)
    cl.extend(enc.clauses)
print('vertices', N, 'clauses', len(cl), flush=True)
S = Cadical153(bootstrap_with=cl)

def adj_from_model(m):
    ms = set(l for l in m if l > 0)
    act = [ACT(v) in ms for v in range(N)]
    adj = [set() for _ in range(N)]
    for a in range(N):
        for b in range(a + 1, N):
            if E(a, b) in ms:
                adj[a].add(b); adj[b].add(a)
    return act, adj

def find_path(adj, act, L, start=None):
    # induced path on L vertices; if start given, must start there
    starts = [start] if start is not None else [v for v in range(N) if act[v]]
    for s in starts:
        path = [s]; onpath = {s}
        # blocked count: vertices adjacent to path (excluding last) cannot be used
        def rec():
            if len(path) == L:
                return list(path)
            last = path[-1]
            for w in adj[last]:
                if w in onpath: continue
                ok = True
                for u in path[:-1]:
                    if w in adj[u]:
                        ok = False; break
                if not ok: continue
                if start is None and len(path) == 1 and w < s:
                    pass
                path.append(w); onpath.add(w)
                r = rec()
                if r: return r
                path.pop(); onpath.discard(w)
            return None
        r = rec()
        if r: return r
    return None

def all_paths(adj, act, L, start=None, limit=40):
    out = []
    starts = [start] if start is not None else [v for v in range(N) if act[v]]
    for s in starts:
        path = [s]; onpath = {s}
        def rec():
            if len(out) >= limit: return
            if len(path) == L:
                if start is not None or path[0] < path[-1]:
                    out.append(list(path))
                return
            last = path[-1]
            for w in adj[last]:
                if w in onpath: continue
                if any(w in adj[u] for u in path[:-1]): continue
                path.append(w); onpath.add(w)
                rec()
                path.pop(); onpath.discard(w)
        rec()
        if len(out) >= limit: break
    return out

BLOCKED = []
def block(path):
    BLOCKED.append([names[v] for v in path])
    c = []
    for i in range(len(path) - 1):
        c.append(-E(path[i], path[i + 1]))
    for i in range(len(path)):
        for j in range(i + 2, len(path)):
            c.append(E(path[i], path[j]))
    S.add_clause(c)

t0 = time.time()
it = 0
while True:
    it += 1
    if not S.solve():
        print('UNSAT after', it, 'iterations', round(time.time() - t0, 1), 's', flush=True)
        if os.environ.get('PATHS_OUT'):
            import json
            json.dump({'args': sys.argv[1:], 'names': names, 'paths': BLOCKED}, open(os.environ['PATHS_OUT'], 'w'))
            print('wrote', len(BLOCKED), 'blocking paths to', os.environ['PATHS_OUT'], flush=True)
        break
    act, adj = adj_from_model(S.get_model())
    added = 0
    for p in all_paths(adj, act, LH, start=idx['h'], limit=KBLOCK):
        block(p); added += 1
    for q in ([] if os.environ.get('NO9') else all_paths(adj, act, LP, limit=KBLOCK)):
        block(q); added += 1
    if not added:
        print('SAT: locally consistent configuration found at iteration', it, flush=True)
        for a in range(N):
            if act[a]:
                print(names[a], sorted(names[b] for b in adj[a]))
        break
    if it % 500 == 0:
        print('it', it, round(time.time() - t0, 1), 's', flush=True)
    if it >= MAXIT:
        print('stopped at', it); break
