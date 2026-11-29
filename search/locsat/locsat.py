# Local-configuration SAT test for (K_d): rooted girth-5 graph, non-root degrees >= DMIN, L(r) <= LMAX.
# Model = finite induced piece S of a hypothetical counterexample G (sound abstraction):
#   vertex 0 = r; vertex 1 = seed at depth SEED; others = pool (may be unused).
#   depth one-hot 0..DEPTHMAX, edges only between depths differing by <= 1, depth 1 <=> adjacent to r;
#   every used non-root vertex has a neighbour one level up (its BFS parent is put into S);
#   vertices within model-distance R of the seed are "closed": >= DMIN neighbours in S (pick DMIN of its real ones);
#   no triangle (eager), no C4 (lazy), no induced path from r on LMAX + 1 vertices (lazy).
# Real G restricted to (seed ball + chosen neighbours + parent chains) satisfies all constraints, so UNSAT with a
# pool large enough to host that set means: no counterexample has a vertex at depth SEED.
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
args = dict(a.split('=') for a in sys.argv[1:])
N = int(args.get('N', 30)); DMIN = int(args.get('DMIN', 4)); LMAX = int(args.get('LMAX', 7))
SEED = int(args.get('SEED', 4)); R = int(args.get('R', 1)); DM = int(args.get('DM', LMAX - 1))
vp = IDPool(); cl = []
E = lambda u, v: vp.id(('e', min(u, v), max(u, v)))
D = lambda v, d: vp.id(('d', v, d))
U = lambda v: vp.id(('u', v))
C = lambda k, v: vp.id(('c', k, v))
P = lambda v, w: vp.id(('p', v, w))
V = range(N)
cl += [[U(0)], [D(0, 0)], [U(1)], [D(1, SEED)]]
for v in V:
    lits = [D(v, d) for d in range(DM + 1)]
    cl.append([-U(v)] + lits)
    for a, b in itertools.combinations(lits, 2): cl.append([-a, -b])
    for l in lits: cl.append([U(v), -l])
    if v: cl.append([-D(v, 0)])
for u, v in itertools.combinations(V, 2):
    cl += [[-E(u, v), U(u)], [-E(u, v), U(v)]]
    for du in range(DM + 1):
        for dv in range(DM + 1):
            if abs(du - dv) > 1: cl.append([-E(u, v), -D(u, du), -D(v, dv)])
for v in V[1:]:
    cl += [[-D(v, 1), E(0, v)], [-E(0, v), D(v, 1)]]
    # parent
    ws = [w for w in V if w != v]
    cl.append([-U(v)] + [P(v, w) for w in ws])
    for w in ws:
        cl.append([-P(v, w), E(v, w)])
        for d in range(1, DM + 1): cl.append([-P(v, w), -D(v, d), D(w, d - 1)])
for u, v, w in itertools.combinations(V, 3): cl.append([-E(u, v), -E(v, w), -E(u, w)])
# closure
cl.append([C(0, 1)])
for v in V:
    if v != 1: cl.append([-C(0, v)])
for k in range(R):
    for v in V:
        # C(k+1, w) <- C(k, v) & E(v, w); also C(k, v) -> C(k+1, v)
        cl.append([-C(k, v), C(k + 1, v)])
        for w in V:
            if w != v: cl.append([-C(k, v), -E(v, w), C(k + 1, w)])
for v in V[1:]:
    nc = [vp.id(('nc', v, i)) for i in range(DMIN)]
    for x in nc: cl += [[x, C(R, v)], [-x, -C(R, v)]]
    enc = CardEnc.atleast([E(v, w) for w in V if w != v] + nc, bound=DMIN, vpool=vp, encoding=EncType.seqcounter)
    cl += enc.clauses
# pool symmetry: used is monotone along the pool
for v in range(2, N - 1): cl.append([U(v), -U(v + 1)])
s = Cadical153(bootstrap_with=cl)
it = 0
while True:
    it += 1
    if not s.solve():
        print(f"UNSAT after {it} rounds (N={N} DMIN={DMIN} LMAX={LMAX} SEED={SEED} R={R})"); break
    m = set(l for l in s.get_model() if l > 0)
    adj = {v: set() for v in V}
    for u, v in itertools.combinations(V, 2):
        if E(u, v) in m: adj[u].add(v); adj[v].add(u)
    cuts = 0
    for u, v in itertools.combinations(V, 2):  # C4 cuts
        com = sorted(adj[u] & adj[v])
        for x, y in itertools.combinations(com, 2):
            s.add_clause([-E(u, x), -E(x, v), -E(v, y), -E(y, u)]); cuts += 1
    found = []
    def dfs(path, blocked):
        if len(found) > 200: return
        if len(path) == LMAX + 1:
            found.append(list(path)); return
        last = path[-1]
        for y in adj[last]:
            if y not in blocked: path.append(y); dfs(path, blocked | adj[last] | {last}); path.pop()
    dfs([0], {0})
    for p in found:
        es = [-E(p[i], p[i + 1]) for i in range(len(p) - 1)]
        ch = [E(p[i], p[j]) for i in range(len(p)) for j in range(i + 2, len(p))]
        s.add_clause(es + ch); cuts += 1
    if cuts == 0:
        used = [v for v in V if U(v) in m]
        dep = {v: next(d for d in range(DM + 1) if D(v, d) in m) for v in used}
        print(f"SAT model after {it} rounds: used {len(used)}")
        for v in used: print(v, 'depth', dep[v], 'closed', C(R, v) in m, 'nbrs', sorted(adj[v]))
        break
    if it % 50 == 0: print('round', it, 'cuts', cuts, flush=True)
