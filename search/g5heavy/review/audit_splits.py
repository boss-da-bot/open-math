"""Exhaustiveness audit of the L4 (30 cases) and L0 (96 leaves) splits, from the CONTENT of the leaf spec files
(not their names, not the generators). For every possible real situation (an assignment of N1 parents to the y_j for
L4; distances of z's and y's further neighbours and N1 parents of the a_i for L0) it finds a certified leaf whose
spec describes that situation up to a renaming of interchangeable labels, and it checks that the per-index template of
each leaf is uniform, so such renamings really map the spec onto itself."""
import itertools, re, os, glob, collections
os.chdir(os.path.dirname(os.path.abspath(__file__)) + '/..')
def load(f):
    sp = {}; exec(open(f).read(), sp); return sp
def verified(base):
    for c in (base + '.chk', base + '.chkc'):
        if os.path.exists(c) and re.search(r'^.?s VERIFIED', open(c, errors='ignore').read(), re.M): return True
    return False
def setparts(items):
    if not items: yield []; return
    a, rest = items[0], items[1:]
    for p in setparts(rest):
        yield [[a]] + p
        for i in range(len(p)): yield p[:i] + [[a] + p[i]] + p[i + 1:]
bad = []
# ---------------- L4 ----------------
L4 = {}
for f in glob.glob('split/spec_u1s_*.py'):
    if f.endswith(('6_p6.py', '6_p6_dq.py')): continue
    sp = load(f); E = set(map(frozenset, sp['EDGES']))
    ys = [f'y{j}' for j in range(1, 7)]
    assert all(frozenset(('t', f'f{j}')) in E and frozenset((f'f{j}', f'y{j}')) in E for j in range(1, 7)), f
    par = {}
    for y in ys:
        ps = [v for v in sp['LABELLED'] if frozenset((v, y)) in E and sp['LAYERS'].get(v) == 1]
        assert len(ps) == 1, (f, y, ps); par[y] = ps[0]
    rs = [v for v in sp['LABELLED'] if re.fullmatch(r'r\d+', v)]
    for r in rs: assert frozenset(('h', r)) in E and sp['LAYERS'][r] == 1 and sp['MINDEG'][r] == 4, (f, r)
    n1 = [v for v in sp['LABELLED'] if sp['LAYERS'].get(v) == 1]
    assert len(n1) >= 8, (f, 'h degree', len(n1))
    for j in range(1, 7):   # uniform template for (f_j, y_j)
        assert sp['LAYERS'][f'f{j}'] == 3 and sp['LAYERS'][f'y{j}'] == 2 and sp['MINDEG'][f'y{j}'] == 4 and sp['MINDEG'][f'f{j}'] == 4, f
        assert sp['SLOTDEPTH'].get(f'y{j}') == sp['SLOTDEPTH'].get('y1') and sp['SLOTDEPTH'].get(f'f{j}') == sp['SLOTDEPTH'].get('f1'), f
    blocks = collections.defaultdict(list)
    for y in ys: blocks[par[y]].append(y)
    sig = (tuple(sorted((len(b) for b in blocks.values()), reverse=True)), len(blocks.get('p1', [])))
    base = f[:-3]
    ok = verified(base) and re.search(r'^UNSAT', open(base + '.log').read(), re.M)
    assert sig not in L4, ('duplicate L4 signature', sig, f, L4.get(sig))
    L4[sig] = (f, bool(ok))
cnt = 0
for P in setparts(list(range(6))):
    for pb in [None] + list(range(len(P))):
        sig = (tuple(sorted((len(b) for b in P), reverse=True)), len(P[pb]) if pb is not None else 0)
        cnt += 1
        if sig not in L4 or not L4[sig][1]: bad.append(('L4 uncovered', sig))
print('L4: leaves', len(L4), 'real parent patterns checked', cnt, 'uncovered', sum(1 for b in bad if b[0] == 'L4 uncovered'))
# ---------------- L0 ----------------
leaves = open('split/L0_leaves.txt').read().split()
L0 = {}
for n in leaves:
    f = f'split/spec_{n}.py'; sp = load(f); E = set(map(frozenset, sp['EDGES'])); LY = sp['LAYERS']
    assert [frozenset(e) for e in [('h', 'p'), ('p', 'x'), ('x', 'z'), ('z', 'y')]] and all(frozenset(e) in E for e in [('h', 'p'), ('p', 'x'), ('x', 'z'), ('z', 'y')]), f
    assert (LY['h'], LY['p'], LY['x'], LY['z'], LY['y']) == (0, 1, 2, 3, 4), f
    ws = sorted(v for v in sp['LABELLED'] if re.fullmatch(r'w\d', v)); vs = sorted(v for v in sp['LABELLED'] if re.fullmatch(r'v\d', v))
    assert len(ws) == 2 and len(vs) == 3, f
    PAR = sp.get('PARENTED', {})
    for w in ws:
        assert frozenset(('z', w)) in E and sp['MINDEG'][w] == 4 and PAR.get(w) == LY[w] - 1, (f, w)
    wd = tuple(sorted(LY[w] for w in ws))
    vd = tuple(sorted(LY[v] for v in vs))
    a_of = {}
    for v in vs:
        assert frozenset(('y', v)) in E and sp['MINDEG'][v] == 4 and sp['SLOTDEPTH'].get(v) == 1, (f, v)
        a = [u for u in sp['LABELLED'] if re.fullmatch(r'a\d', u) and frozenset((u, v)) in E]
        if a: a_of[v] = a[0]; assert LY[a[0]] == 2 and sp['MINDEG'][a[0]] == 4 and v not in PAR, (f, v)
        elif LY[v] <= 4: assert PAR.get(v) == LY[v] - 1, (f, v, 'chain')
    d3 = [v for v in vs if LY[v] == 3]
    if a_of:
        assert set(a_of) == set(d3), (f, 'refinement must label a parent for every distance-3 v')
        par = {}
        for v, a in a_of.items():
            ps = [u for u in sp['LABELLED'] if LY.get(u) == 1 and frozenset((u, a)) in E]
            assert len(ps) == 1, (f, a, ps); par[v] = ps[0]
        blocks = collections.defaultdict(list)
        for v in d3: blocks[par[v]].append(v)
        sig = (wd, vd, tuple(sorted((len(b) for b in blocks.values()), reverse=True)), len(blocks.get('p', [])))
    else:
        sig = (wd, vd)
    n1 = [u for u in sp['LABELLED'] if LY.get(u) == 1]
    assert len(n1) >= 8, (f, 'h degree')
    ok = verified(f'split/spec_{n}') and re.search(r'^UNSAT', open(f'split/spec_{n}.log').read(), re.M)
    assert sig not in L0, ('duplicate', sig)
    L0[sig] = bool(ok)
cnt = 0; unc = 0
for wd in itertools.product((2, 3, 4), repeat=2):
    for vd in itertools.product((3, 4, 5), repeat=3):
        W, Vd = tuple(sorted(wd)), tuple(sorted(vd))
        if L0.get((W, Vd)): cnt += 1; continue
        d3 = [i for i in range(3) if vd[i] == 3]
        for P in setparts(d3):
            for pb in [None] + list(range(len(P))):
                cnt += 1
                sig = (W, Vd, tuple(sorted((len(b) for b in P), reverse=True)), len(P[pb]) if pb is not None else 0)
                if not L0.get(sig): unc += 1; bad.append(('L0 uncovered', sig))
print('L0: leaves', len(L0), 'real situations checked', cnt, 'uncovered', unc)
print('VERDICT', 'both splits exhaustive and every covering leaf certified' if not bad else bad[:10])
