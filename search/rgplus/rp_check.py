# R_P check (rp_check.py): X <= (L-2)|N2| - 2 max_P |C(P)| for H connected; derived from ballcheck.py.
# Check Claim A on random rooted girth-5 graphs with ecc(r) = 2:
#   with k = L(r) - 3 and X = sum_{N2} s:  X <= k|N2| + min_P sum_{y in C(P)} (2 s(y) - k)
# and the final consequence X <= k(|N1| + |N2|) when |N2| <= |N1|(|N1| - 2) and H is connected.
import random, sys, networkx as nx
sys.setrecursionlimit(10000)
def Lroot(adj, r):
    best = 0
    def dfs(last, blocked, ln):
        nonlocal best
        best = max(best, ln)
        for y in adj[last]:
            if y not in blocked:
                dfs(y, blocked | adj[last] | {last}, ln + 1)
    dfs(r, {r}, 1)
    return best
def girth5_ok(G, u, v):
    if G.has_edge(u, v) or u == v: return False
    try: return nx.shortest_path_length(G, u, v) >= 4
    except nx.NetworkXNoPath: return True
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
bad = 0; tested = 0
for it in range(4000):
    a = random.randint(2, 6); G = nx.Graph(); r = 0; G.add_node(0); nid = 1; par = {}
    N1 = list(range(1, a + 1))
    for p in N1: G.add_edge(0, p)
    nid = a + 1; N2 = []
    for p in N1:
        for _ in range(random.randint(1, 4)):
            G.add_edge(p, nid); par[nid] = p; N2.append(nid); nid += 1
    for _ in range(random.randint(0, 3 * len(N2))):
        u, v = random.sample(N2, 2)
        if par[u] != par[v] and girth5_ok(G, u, v): G.add_edge(u, v)
    if min(d for x, d in G.degree() if x != 0) < 2: continue
    adj = {x: set(G[x]) for x in G}
    L = Lroot(adj, 0); k = L - 3
    if k < 1: continue
    s = {y: sum(1 for z in G[y] if z in par) for y in N2}
    X = sum(s.values())
    H = G.subgraph(N2)
    if not nx.is_connected(H): continue
    tested += 1
    cmax = max(sum(1 for y in N2 if par[y] == p) for p in N1)
    if X > (L - 2) * len(N2) - 2 * cmax:
        bad += 1; print("RP FAILS", L, a, len(N2), X, cmax)
    if L <= 7 and len(N2) * (a - 2) <= k * a * a and X > k * (a + len(N2)):
        bad += 1; print("RP CONSEQUENCE FAILS", L, a, len(N2), X)
print("tested", tested, "bad", bad)

