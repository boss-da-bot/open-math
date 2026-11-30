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
chainv = set()
if spec.get('PCHAIN'):   # PCHAIN = {v: L}: v's real distance to h is at most L + 1 (its UB) and is witnessed by a parent chain
    # v.p, v.p.p, ... (L depth-0 slots, each owned by the previous one). Sound: the greedy mapping assigns the real
    # parent of each chain vertex to the next chain slot exactly when that parent is not already chosen.
    for v, L in spec['PCHAIN'].items():
        chainv.add(v); cur = v
        for _ in range(L):
            p = f'{cur}.p'; names.append(p); owner[p] = cur; pslots[p] = cur; chainv.add(p); cur = p
N = len(names); idx = {v: i for i, v in enumerate(names)}
if 'UBALL' in spec:   # every vertex (labelled and slot) has distance <= UBALL from h (e.g. 2 for a radius-2 ball)
    spec.setdefault('UB', {})
    for s in names: spec['UB'].setdefault(s, spec['UBALL'])
# ---- optional symmetry breaking (SB = True): consecutive sibling slots o.i, o.(i+1) whose whole slot subtrees have
# identical attributes are interchangeable; the prefix-swap pi is a symmetry of the complete formula (all girth and
# path clauses, which are invariant under vertex permutations fixing h), once the activation-order clause between
# them is dropped. Lex-leader on the edge variables (fixed global order) is then sound for the group they generate.
sbpairs = []      # (tag, pi) with pi a dict index -> index
sbskip = set()
if spec.get('SB'):
    nameset = set(names)
    def extend(m):   # name map on roots -> map on all names by prefix renaming (slot subtrees move with their root)
        out = {}
        for v in names:
            r = next((x for x in m if v == x or v.startswith(x + '.')), None)
            out[v] = v if r is None else m[r] + v[len(r):]
        return out
    def invariant(p):   # pi is a symmetry of the whole formula: check every spec datum the encoding reads
        if set(p.values()) != nameset or p.get('h', 'h') != 'h': return False
        if set(p[v] for v in spec['LABELLED']) != set(spec['LABELLED']): return False
        E1 = set(frozenset(e) for e in spec['EDGES']); N1 = set(frozenset(e) for e in spec.get('NONEDGES', []))
        if set(frozenset(p[x] for x in e) for e in E1) != E1 or set(frozenset(p[x] for x in e) for e in N1) != N1: return False
        O = {v: frozenset(L) for v, L in spec.get('ONLY', {}).items()}
        if {p[v]: frozenset(p[x] for x in L) for v, L in O.items()} != O: return False
        for D in (mindeg, spec.get('LB', {}), spec.get('UB', {}), spec.get('LAYERS', {})):
            if any(D.get(p[v]) != D.get(v) for v in names): return False
        if any((p[v] in pslots) != (v in pslots) for v in names): return False
        if set(p[v] for v in chainv) != chainv: return False
        if any((p[v] in spec.get('NOPARENT', ())) != (v in spec.get('NOPARENT', ())) for v in names): return False
        if any(p[s] in owner and owner[p[s]] != p[owner[s]] for s in owner): return False
        oc = set((t, f'{owner[t]}.{int(t.rsplit(".", 1)[1]) - 1}') for t in owner
                 if t not in pslots and t not in sbskip and int(t.rsplit('.', 1)[1]) > 0)
        if set((p[x], p[y]) for x, y in oc) != oc: return False   # remaining slot-order clauses invariant
        return True
    # sibling groups: all consecutive swaps must be symmetries (with every order clause of the group dropped,
    # since a swap does not preserve the chain act(o.i+1) => act(o.i)); otherwise the group keeps its order clauses
    cand = []
    for o in sorted(set(owner.values())):
        sib = sorted((t for t in owner if owner[t] == o and t not in pslots), key=lambda t: int(t.rsplit('.', 1)[1]))
        ps = [(x, extend({x: y, y: x})) for x, y in zip(sib, sib[1:])]
        if ps and all(not any(p[v] in spec['LABELLED'] for v in names if v not in spec['LABELLED']) for _, p in ps):
            cand.append((sib, ps))
    for sib, ps in cand: sbskip |= set(sib[1:])
    while True:   # fixpoint: discard groups whose swaps are not invariant w.r.t. the current sbskip
        bad = [(sib, ps) for sib, ps in cand if not all(invariant(p) for _, p in ps)]
        if not bad: break
        for sib, ps in bad: sbskip -= set(sib[1:]); cand.remove((sib, ps))
    for sib, ps in cand: sbpairs.extend(ps)
    for gi, g in enumerate(spec.get('SYMGEN', [])):
        p = extend(g)
        if invariant(p): sbpairs.append((f'gen{gi}', p))
        else: print('SYMGEN', gi, 'rejected (not a symmetry of the encoding)')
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
    if s in pslots or s in sbskip: continue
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
if chainv:   # claimed distance d(v) = d >= 2 => a neighbour with claimed distance <= d - 1; d(v) <= 1 => adjacent to h
    assert 'LAYERS' in spec
    hi_ = idx['h']
    for v in sorted(chainv):
        a = idx[v]
        A = [] if v in spec['LABELLED'] else [-ACT(a)]
        cl.append(A + [G(a, 2), E(a, hi_)])
        for d in range(2, K):
            ys = []
            for b in range(N):
                if b == a or b == hi_: continue
                y = pool.id(('chp', a, b, d)); ys.append(y)
                cl.append([-y, E(a, b)]); cl.append([-y, -G(b, d)])
            cl.append(A + [-G(a, d), G(a, d + 1)] + ys)
if sbpairs:
    # canonical lex order (shared convention with check_loc2.py, which implements it separately): vertex key =
    # (position of the labelled root in LABELLED, slot path with 'p' -> -1); edge {u, w} with key(u) < key(w) is
    # ordered by (key(u), key(w))
    def ckey(v):
        r, *rest = v.split('.')
        return (spec['LABELLED'].index(r), tuple(-1 if c == 'p' else int(c) for c in rest))
    vs = sorted(range(N), key=lambda i: ckey(names[i]))
    order = [(min(vs[i], vs[j]), max(vs[i], vs[j])) for i in range(N) for j in range(i + 1, N)]
    nsb = 0
    for sa, pn in sbpairs:
        pi = {i: idx[pn[names[i]]] for i in range(N)}
        A, B = [], []
        for a, b in order:
            pa, pb = pi[a], pi[b]
            if (min(pa, pb), max(pa, pb)) != (a, b):
                A.append(E(a, b)); B.append(E(pa, pb))
        # lex constraint  A >=_lex B  (rows of the earlier slot dominate): e_0 true; e_t => (A_t >= B_t);
        # e_t and A_t = B_t => e_{t+1}
        e = None
        for t in range(len(A)):
            pre = [] if e is None else [-e]
            cl.append(pre + [A[t], -B[t]])
            if t + 1 < len(A):
                e2 = pool.id(('lex', sa, t))
                cl.append(pre + [A[t], B[t], e2]); cl.append(pre + [-A[t], -B[t], e2])
                e = e2
        nsb += 1
    print('symmetry breaking: pairs', nsb)
# export the base model for pathprop (C++): eager triangles; edge-variable map; names
import itertools
if not spec.get('LAZYTRI'):   # LAZYTRI: triangles are added lazily by pathprop (T lines in the clause log)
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
