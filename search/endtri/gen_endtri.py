# Generate a Lean proof (EndTriP8 main lemma) from the reveal-game strategy of
# search/conj/game_ord3.py with ENDTF=4 (every triangle through q0 contains q1).
# Usage: python3 gen_endtri.py DEPTH > body.lean
import os, sys
sys.path.insert(0, '/workspace/open-math/search/conj')
DEPTH = int(sys.argv[1]) if len(sys.argv) > 1 else 7
os.environ['ENDTF'] = '4'
sys.argv = ['x', '3', '4', '8', str(DEPTH), '0', str(DEPTH)]
import game_ord3 as g
sys.setrecursionlimit(100000)

def adj(i, j): return f"a_{i}_{j}" if i < j else f"a_{j}_{i}.symm"
def nadj(i, j): return f"n_{i}_{j}" if i < j else f"(fun (hh : G.Adj v{i} v{j}) => n_{j}_{i} hh.symm)"
def ne(i, j): return f"d_{i}_{j}" if i < j else f"(Ne.symm d_{j}_{i})"

out = []
def emit(ind, s): out.append("  " * ind + s)
stats = {'leaf': 0, 'c4': 0, 'tri': 0, 'dist': 0, 'reveal': 0}

def find_ip(A, t=8):
    k = len(A)
    def ext(p, blocked):
        if len(p) >= t: return p
        last = p[-1]; m = A[last] & ~blocked; nb = blocked | A[last]
        while m:
            w = (m & -m).bit_length() - 1; m &= m - 1
            r = ext(p + [w], nb | (1 << w))
            if r: return r
        return None
    for s in range(k):
        r = ext([s], 1 << s)
        if r: return r

def short_path(A, a, b):
    # BFS path in revealed graph
    prev = {a: None}; fr = [a]
    while fr:
        nf = []
        for x in fr:
            m = A[x]
            while m:
                y = (m & -m).bit_length() - 1; m &= m - 1
                if y not in prev: prev[y] = x; nf.append(y)
        fr = nf
    if b not in prev: return None
    p = [b]
    while prev[p[-1]] is not None: p.append(prev[p[-1]])
    return p[::-1]

memo = {}
def choose(A, depth):
    key = (tuple(A), depth)
    if key in memo: return memo[key]
    sc = [g.lip_end(A, v) for v in range(len(A))]
    for v in sorted(range(len(A)), key=lambda v: -sc[v]):
        if bin(A[v]).count('1') < 3 and g.all_ok(A, v, depth):
            memo[key] = v; return v
    memo[key] = None; return None

def leaf(A, ind):
    p = find_ip(A)
    stats['leaf'] += 1
    es = " ".join(adj(p[i], p[i + 1]) for i in range(7))
    ns = " ".join(nadj(p[i], p[j]) for i in range(8) for j in range(i + 2, 8))
    emit(ind, f"have L := IP_eight (G := G) {es} {ns}")
    emit(ind, "have := length_le_path_of_isInducedPath G _ (isInducedPath_of_IP L)")
    emit(ind, "simpa using this")

def prove(A, depth, ind):
    if g.has_ip(A, len(A), 8):
        leaf(A, ind); return
    v = choose(A, depth)
    assert v is not None, "no winning move"
    k = len(A)
    R = [u for u in range(k) if A[v] >> u & 1]
    assert 1 <= len(R) <= 2
    r1, r2 = R[0], R[-1]
    stats['reveal'] += 1
    emit(ind, f"obtain ⟨v{k}, a_{v}_{k}, x{k}a, x{k}b⟩ := exists_nbr_avoid hδ v{v} v{r1} v{r2}")
    for u in range(k):
        if u == v: emit(ind, f"have d_{u}_{k} : v{u} ≠ v{k} := a_{v}_{k}.ne")
        elif u == r1: emit(ind, f"have d_{u}_{k} : v{u} ≠ v{k} := Ne.symm x{k}a")
        elif u == r2: emit(ind, f"have d_{u}_{k} : v{u} ≠ v{k} := Ne.symm x{k}b")
        else: emit(ind, f"have d_{u}_{k} : v{u} ≠ v{k} := fun h => {nadj(v, u)} (by rw [h]; exact a_{v}_{k})")
    order = [u for u in range(k) if u != v]
    split(A, depth, ind, k, v, order, 0, 1 << v)

def contradiction(A, k, S, new):
    # S: current positive set (bitmask over old vertices) including new
    # C4: new and a in S share a common old neighbour c
    m = S & ~(1 << new)
    while m:
        a = (m & -m).bit_length() - 1; m &= m - 1
        c_m = A[a] & A[new]
        if c_m:
            c = (c_m & -c_m).bit_length() - 1
            return ('c4', a, c)
    # triangle at v0 not through v1: new vertex k adjacent to v0 and to a, a ~ v0, a != 1
    if S & 1:
        t = S & A[0] & ~(1 << 1)
        if t:
            a = (t & -t).bit_length() - 1
            return ('tri', a)
    # distance
    B = list(A) + [S]
    for u in range(k):
        if S >> u & 1: B[u] |= 1 << k
    p = short_path(B, 0, 4)
    if p is not None and len(p) - 1 < 4:
        return ('dist', p)
    return None

def close(A, k, S, c, ind):
    if c[0] == 'c4':
        _, a, cc = c
        # we need the most recent positive 'new'; c4 k-new-cc-a
        new = c[3] if len(c) > 3 else None
    raise NotImplementedError

def split(A, depth, ind, k, v, order, i, S):
    if i == len(order):
        B = list(A) + [S]
        for u in range(k):
            if S >> u & 1: B[u] |= 1 << k
        assert g.dist(B, 0, 4) >= 4
        # must be one of the game's options
        assert S in g.options(A, v), "not a game option"
        prove(B, depth - 1, ind)
        return
    u = order[i]
    emit(ind, f"rcases em (G.Adj v{u} v{k}) with a_{u}_{k} | n_{u}_{k}")
    # positive branch
    emit(ind, "·")
    S2 = S | (1 << u)
    c = contradiction(A, k, S2, u)
    ind2 = ind + 1
    if c is None:
        split(A, depth, ind2, k, v, order, i + 1, S2)
    else:
        if c[0] == 'c4':
            _, a, cc = c
            stats['c4'] += 1
            emit(ind2, f"exact (c4 hC4 {adj(k, u)} {adj(u, cc)} {adj(cc, a)} {adj(a, k)} {ne(k, cc)} {ne(u, a)}).elim")
        elif c[0] == 'tri':
            _, a = c
            stats['tri'] += 1
            emit(ind2, f"exact ((hT0 {adj(0, k)} {adj(0, a)} {adj(k, a)}).elim (fun h => {ne(k, 1)} h) (fun h => {ne(a, 1)} h)).elim")
        else:
            p = c[1]; L = len(p) - 1
            stats['dist'] += 1
            emit(ind2, f"exact (dl{L} hd " + " ".join(adj(p[t], p[t + 1]) for t in range(L)) + ").elim")
    emit(ind, "·")
    split(A, depth, ind + 1, k, v, order, i + 1, S)

A = [0] * 5
for t in range(4): A[t] |= 1 << (t + 1); A[t + 1] |= 1 << t
prove(A, DEPTH, 1)
print("\n".join(out))
print("-- stats", stats, file=sys.stderr)
