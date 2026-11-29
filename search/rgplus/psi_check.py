# Is Psi := e(N2,N3) + sum_{N3}(deg-6) + sum_{N4+}(deg-6) <= 4|N1| when L(r) <= 7?  (Psi >= Phi by E2S(7).)
import random, sys, networkx as nx
sys.setrecursionlimit(10000)
from rootcd_check import Lroot, girth5_graph
random.seed(int(sys.argv[1])); worst = -10**9; cnt = 0
for it in range(int(sys.argv[2])):
    n = random.randint(12, 26); G = nx.k_core(girth5_graph(n, random.randint(n, 5 * n)), 2)
    if G.number_of_nodes() < 6 or not nx.is_connected(G): continue
    adj = {x: set(G[x]) for x in G}
    for r in G:
        if Lroot(adj, r) > 7: continue
        d = nx.single_source_shortest_path_length(G, r); a = sum(1 for x in G if d[x] == 1)
        e23 = sum(1 for u, v in G.edges() if {d[u], d[v]} == {2, 3})
        psi = e23 + sum(G.degree(x) - 6 for x in G if d[x] >= 3)
        cnt += 1; worst = max(worst, psi - 4 * a)
        if psi > 4 * a: print("PSI > 4a", r, psi, a)
print("cases", cnt, "max psi - 4a", worst)
