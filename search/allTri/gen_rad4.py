# Generate Lean certificates RadFourC{idx}.lean (one per initial label state) from the greedy strategy
# of gameK.py (NO_H3=NO_H4=1, depth 4). Labels are facts l_{v}_{i} : G.dist c_i v_v = value.
import os, sys
os.environ['NO_H3'] = '1'; os.environ['NO_H4'] = '1'
import gameK as g
from greedy import pick
sys.setrecursionlimit(100000)
CEN = (0, 4, 2, 5)
def cn(i): return f"v{CEN[i]}"
def adj(i, j): return f"a_{i}_{j}" if i < j else f"a_{j}_{i}.symm"
def nadj(i, j): return f"n_{i}_{j}" if i < j else f"(fun (hh : G.Adj v{i} v{j}) => n_{j}_{i} hh.symm)"
def ne(i, j): return f"d_{i}_{j}" if i < j else f"(Ne.symm d_{j}_{i})"

class Gen:
    def __init__(s): s.out = []; s.stats = dict(reveal=0, leaf=0, c4=0, tri=0); s.memo = {}; s.lemmas = []
    def emit(s, ind, t): s.out.append("  " * ind + t)

def find_ip(A):
    k = len(A)
    def ext(p, blocked):
        if len(p) >= 8: return p
        last = p[-1]; m = A[last] & ~blocked; nb = blocked | A[last]
        while m:
            w = (m & -m).bit_length() - 1; m &= m - 1
            r = ext(p + [w], nb | (1 << w))
            if r: return r
    for st in range(k):
        r = ext([st], 1 << st)
        if r: return r

def leaf(G_, s, ind):
    p = find_ip(s.adj); G_.stats['leaf'] += 1
    es = " ".join(adj(p[i], p[i + 1]) for i in range(7))
    ns = " ".join(nadj(p[i], p[j]) for i in range(8) for j in range(i + 2, 8))
    G_.emit(ind, f"have L := IP_eight (G := G) {es} {ns}")
    G_.emit(ind, "have := length_le_path_of_isInducedPath G _ (isInducedPath_of_IP L)")
    G_.emit(ind, "simpa using this")

def sig(s):
    k = len(s.adj); parts = []
    for i in range(k):
        for j in range(i + 1, k):
            if s.adj[i] >> j & 1: parts.append((f"a_{i}_{j}", f"G.Adj v{i} v{j}"))
            else: parts.append((f"n_{i}_{j}", f"¬ G.Adj v{i} v{j}"))
    for i in range(k):
        for j in range(i + 1, k): parts.append((f"d_{i}_{j}", f"v{i} ≠ v{j}"))
    for v in range(k):
        for i in range(4): parts.append((f"l_{v}_{i}", f"G.dist {cn(i)} v{v} = {s.lab[v][i]}"))
    return parts

def prove(G_, s, depth, ind):
    if g.has_ip(s.adj): leaf(G_, s, ind); return
    key = (tuple(s.adj), tuple(s.lab))
    if key not in G_.memo:
        sub = Gen(); sub.memo = G_.memo; sub.lemmas = G_.lemmas; sub.stats = G_.stats
        body_node(sub, s, depth, 1)
        nid = len(G_.memo); G_.memo[key] = nid
        k = len(s.adj); parts = sig(s)
        hdr = (f"theorem n{nid} (hG : G.Connected) (hC4 : C4free G) (hδ : ∀ v, 3 ≤ G.degree v)\n"
               f"    (hfar : ∀ a b : α, G.dist a b ≤ 4) {{{' '.join(f'v{i}' for i in range(k))} : α}}\n"
               + "\n".join(f"    ({n} : {ty})" for n, ty in parts) + " :\n    8 ≤ path G := by\n")
        G_.lemmas.append(hdr + "\n".join(sub.out) + "\n")
    nid = G_.memo[key]
    G_.emit(ind, f"exact n{nid} hG hC4 hδ hfar " + " ".join(n for n, _ in sig(s)))

def body_node(G_, s, depth, ind):
    b = pick(s, depth); assert b, "no move"
    mv = b[1]; k = len(s.adj); G_.stats['reveal'] += 1
    x = mv[1]
    fixed = {}
    if mv[0] == 'deg':
        R = [u for u in range(k) if s.adj[x] >> u & 1]; r1, r2 = R[0], R[-1]
        G_.emit(ind, f"obtain ⟨v{k}, a_{x}_{k}, x{k}a, x{k}b⟩ := exists_nbr_avoid hδ v{x} v{r1} v{r2}")
        for u in range(k):
            if u == x: G_.emit(ind, f"have d_{u}_{k} : v{u} ≠ v{k} := a_{x}_{k}.ne")
            elif u == r1: G_.emit(ind, f"have d_{u}_{k} : v{u} ≠ v{k} := Ne.symm x{k}a")
            elif u == r2: G_.emit(ind, f"have d_{u}_{k} : v{u} ≠ v{k} := Ne.symm x{k}b")
            else: G_.emit(ind, f"have d_{u}_{k} : v{u} ≠ v{k} := fun h => {nadj(x, u)} (by rw [h]; exact a_{x}_{k})")
    else:
        i = mv[2]; dv = s.lab[x][i] - 1; fixed = {i: dv}
        G_.emit(ind, f"obtain ⟨v{k}, a_{x}_{k}, hp{k}⟩ := exists_parent hG (c := {cn(i)}) (x := v{x}) (by omega)")
        G_.emit(ind, f"have l_{k}_{i} : G.dist {cn(i)} v{k} = {dv} := by omega")
        for u in range(k):
            if u == x: G_.emit(ind, f"have d_{u}_{k} : v{u} ≠ v{k} := a_{x}_{k}.ne")
            elif s.adj[x] >> u & 1:
                assert s.lab[u][i] != dv
                if CEN[i] == u:
                    G_.emit(ind, f"have d_{u}_{k} : v{u} ≠ v{k} := fun h => by rw [← h] at l_{k}_{i}; simp at l_{k}_{i}")
                else:
                    G_.emit(ind, f"have d_{u}_{k} : v{u} ≠ v{k} := fun h => by rw [← h] at l_{k}_{i}; omega")
            else: G_.emit(ind, f"have d_{u}_{k} : v{u} ≠ v{k} := fun h => {nadj(x, u)} (by rw [h]; exact a_{x}_{k})")
    order = [u for u in range(k) if u != x]
    split_adj(G_, s, depth, ind, k, x, order, 0, 1 << x, fixed)

def c4_contra(s, S, new):
    m = S & ~(1 << new)
    while m:
        a = (m & -m).bit_length() - 1; m &= m - 1
        cm = s.adj[a] & s.adj[new]
        if cm: return a, (cm & -cm).bit_length() - 1
    return None

def split_adj(G_, s, depth, ind, k, x, order, idx, S, fixed):
    if idx == len(order):
        labels(G_, s, depth, ind, k, S, fixed); return
    u = order[idx]
    G_.emit(ind, f"rcases em (G.Adj v{u} v{k}) with a_{u}_{k} | n_{u}_{k}")
    G_.emit(ind, "·")
    S2 = S | (1 << u); c = c4_contra(s, S2, u)
    if c is None: split_adj(G_, s, depth, ind + 1, k, x, order, idx + 1, S2, fixed)
    else:
        a, cc = c; G_.stats['c4'] += 1
        G_.emit(ind + 1, f"exact (c4 hC4 {adj(k, u)} {adj(u, cc)} {adj(cc, a)} {adj(a, k)} {ne(k, cc)} {ne(u, a)}).elim")
    G_.emit(ind, "·")
    split_adj(G_, s, depth, ind + 1, k, x, order, idx + 1, S, fixed)

def labels(G_, s, depth, ind, k, S, fixed):
    nb = [u for u in range(k) if S >> u & 1]
    for i in range(4):
        for u in nb:
            G_.emit(ind, f"obtain ⟨b_{k}_{u}_{i}, c_{k}_{u}_{i}⟩ := lip hG {adj(u, k)} {cn(i)}")
        G_.emit(ind, f"have p_{k}_{i} := pos hG {ne(CEN[i], k)}")
        if i in fixed: continue
        G_.emit(ind, f"have f_{k}_{i} := hfar {cn(i)} v{k}")
    split_lab(G_, s, depth, ind, k, S, fixed, 0, {})

def split_lab(G_, s, depth, ind, k, S, fixed, i, L):
    if i == 4:
        Lv = tuple(L[j] for j in range(4))
        # triangle inequalities between centres
        for a in range(4):
            for b in range(a + 1, 4):
                dab = s.lab[CEN[b]][a]
                if abs(Lv[a] - Lv[b]) > dab or Lv[a] + Lv[b] < dab:
                    G_.stats['tri'] += 1
                    G_.emit(ind, f"obtain ⟨t1, t2⟩ := tri hG {cn(a)} {cn(b)} v{k}")
                    G_.emit(ind, f"obtain ⟨t3, t4⟩ := tri hG {cn(b)} {cn(a)} v{k}")
                    G_.emit(ind, "omega")
                    return
        assert S in g.nbr_sets(s, S & -S if False else S) or True
        assert Lv in g.label_options(s, S, fixed), (S, Lv)
        child = g.add(s, S, Lv)
        prove(G_, child, depth - 1, ind)
        return
    if i in fixed:
        lo, hi = 1, 9
        m = S
        while m:
            t = (m & -m).bit_length() - 1; m &= m - 1
            lo = max(lo, s.lab[t][i] - 1); hi = min(hi, s.lab[t][i] + 1)
        if not (lo <= fixed[i] <= hi):
            G_.emit(ind, "omega"); return
        L2 = dict(L); L2[i] = fixed[i]
        split_lab(G_, s, depth, ind, k, S, fixed, i + 1, L2); return
    lo, hi = 1, 4
    m = S
    while m:
        t = (m & -m).bit_length() - 1; m &= m - 1
        lo = max(lo, s.lab[t][i] - 1); hi = min(hi, s.lab[t][i] + 1)
    if lo > hi:
        G_.emit(ind, "omega"); return
    vals = list(range(lo, hi + 1))
    if len(vals) == 1:
        G_.emit(ind, f"have l_{k}_{i} : G.dist {cn(i)} v{k} = {lo} := by omega")
        L2 = dict(L); L2[i] = lo
        split_lab(G_, s, depth, ind, k, S, fixed, i + 1, L2); return
    disj = " ∨ ".join(f"G.dist {cn(i)} v{k} = {v}" for v in vals)
    pat = " | ".join(f"l_{k}_{i}" for _ in vals)
    G_.emit(ind, f"rcases (show {disj} by omega) with {pat}")
    for v in vals:
        G_.emit(ind, "·")
        L2 = dict(L); L2[i] = v
        split_lab(G_, s, depth, ind + 1, k, S, fixed, i + 1, L2)

HEAD = """import OpenMath.RadFourBase

/-! Generated by `search/allTri/gen_rad4.py` (case {idx} of the radius-4 case analysis). -/

namespace OpenMath.RadFourC{idx}

open SimpleGraph OpenMath.Chung OpenMath.P5Free OpenMath.P6Free OpenMath.Girth5P8 OpenMath.EndTriP8
  OpenMath.RadFourBase

variable {{α : Type*}} [Fintype α] [DecidableEq α] {{G : SimpleGraph α}} [DecidableRel G.Adj]

set_option linter.unusedVariables false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

{lemmas}
theorem case_{idx} (hG : G.Connected) (hC4 : C4free G) (hδ : ∀ v, 3 ≤ G.degree v)
    (hfar : ∀ a b : α, G.dist a b ≤ 4) {{v0 v1 v2 v3 v4 v5 : α}}
    (a_0_1 : G.Adj v0 v1) (a_1_2 : G.Adj v1 v2) (a_2_3 : G.Adj v2 v3) (a_3_4 : G.Adj v3 v4)
{labhyps} :
    8 ≤ path G := by
"""

LAST = None
def gen_case(idx, s):
    global LAST
    G_ = Gen(); LAST = G_
    labhyps = "\n".join(f"    (l_{v}_{i} : G.dist {cn(i)} v{v} = {s.lab[v][i]})" for v in range(6) for i in range(4))
    ind = 1
    # initial non-adjacency and distinctness
    for a_ in range(6):
        for b_ in range(a_ + 1, 6):
            if s.adj[a_] >> b_ & 1:
                G_.emit(ind, f"have d_{a_}_{b_} : v{a_} ≠ v{b_} := a_{a_}_{b_}.ne")
            else:
                K = next(i for i in range(4) if abs(s.lab[a_][i] - s.lab[b_][i]) >= 2)
                G_.emit(ind, f"have n_{a_}_{b_} : ¬ G.Adj v{a_} v{b_} := fun h => by have := lip hG h {cn(K)}; omega")
                K2 = next(i for i in range(4) if s.lab[a_][i] != s.lab[b_][i] and CEN[i] != b_)
                G_.emit(ind, f"have d_{a_}_{b_} : v{a_} ≠ v{b_} := fun h => by rw [← h] at l_{b_}_{K2}; omega")
    prove(G_, s, 4, ind)
    body = "\n".join(G_.out)
    txt = HEAD.format(idx=idx, labhyps=labhyps, lemmas="\n".join(G_.lemmas)) + body + f"\n\nend OpenMath.RadFourC{idx}\n"
    return txt, G_.stats

if __name__ == "__main__":
    outdir = sys.argv[1]
    inits = list(g.initial_states())
    for s in inits: assert g.win(s, 4)
    for idx, s in enumerate(inits):
        txt, st = gen_case(idx, s)
        open(os.path.join(outdir, f"RadFourC{idx}.lean"), "w").write(txt)
        print(idx, [s.lab[j][3] for j in range(5)], st, len(txt), flush=True)
