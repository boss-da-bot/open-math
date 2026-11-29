# Rooted class deletion at any radius: F = G - r - N1, k = L(r) - 3, P in N1, C(P) its children.
# Key inequality: 2e(F) <= k(|W| - |C(P)|) + 2 sum_{C(P)} deg_F   (F connected; uses RG+(L - 2) on K + y).
# Consequence: 2m <= (L - 1)(n - 1) when |N2| <= a(a - 2) + 2(a - L + 1)|N>=3|/(L - 3).
# Random connected girth-5 graphs, every vertex as root; L(r) computed exactly.
import random, sys, networkx as nx
sys.setrecursionlimit(10000)
def Lroot(adj, r):
    best = 0
    def dfs(last, blocked, ln):
        nonlocal best
        best = max(best, ln)
        for y in adj[last]:
            if y not in blocked: dfs(y, blocked | adj[last] | {last}, ln + 1)
    dfs(r, {r}, 1); return best
def girth5_graph(n, tries):
    G = nx.path_graph(n)
    for _ in range(tries):
        u, v = random.sample(range(n), 2)
        if G.has_edge(u, v): continue
        try:
            if nx.shortest_path_length(G, u, v) < 4: continue
        except nx.NetworkXNoPath: pass
        G.add_edge(u, v)
    return G
if __name__ == "__main__":
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    tested = bad = cons = 0
    for it in range(int(sys.argv[2]) if len(sys.argv) > 2 else 300):
        n = random.randint(10, 22); G = girth5_graph(n, random.randint(n, 4 * n))
        G = nx.k_core(G, 2)
        if G.number_of_nodes() < 6 or not nx.is_connected(G): continue
        adj = {x: set(G[x]) for x in G}
        for r in G:
            L = Lroot(adj, r); k = L - 3
            if k < 2: continue
            dist = nx.single_source_shortest_path_length(G, r)
            N1 = [x for x in G if dist[x] == 1]; N2 = [x for x in G if dist[x] == 2]
            W = [x for x in G if dist[x] >= 2]; F = G.subgraph(W)
            if not W or not nx.is_connected(F): continue
            tested += 1
            EF = 2 * F.number_of_edges(); degF = dict(F.degree())
            best = min(k * (len(W) - len([y for y in N2 if P in adj[y]])) + 2 * sum(degF[y] for y in N2 if P in adj[y]) for P in N1)
            if L - 2 <= 6 and EF > best:
                bad += 1; print("KEY FAILS", r, L, EF, best)
            a = len(N1); deep = len(W) - len(N2)
            if L - 2 <= 6 and a >= 3 and k * len(N2) <= k * a * (a - 2) + 2 * (a - L + 1) * deep:
                cons += 1
                if 2 * G.number_of_edges() > (L - 1) * (G.number_of_nodes() - 1): bad += 1; print("CONSEQUENCE FAILS", r, L)
    print("rooted cases", tested, "consequence cases", cons, "bad", bad)
