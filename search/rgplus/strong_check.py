# Strong rooted form: is 2m <= (l-1)(n-1) - c*deg(r) for rooted girth-5 graphs (non-root deg >= 2) with L(r) <= l?
# Report the max of (2m - (l-1)(n-1)) / deg(r) seen, per l.  Includes C5-bouquets and Petersen sanity cases.
import random, sys, networkx as nx
from rootcd_check import Lroot, girth5_graph
random.seed(int(sys.argv[1])); best = {}
def test(G, tag=''):
    adj = {x: set(G[x]) for x in G}
    for r in G:
        if any(G.degree(v) < 2 for v in G if v != r): continue
        L = Lroot(adj, r)
        if L > 8: continue
        val = (2 * G.number_of_edges() - (L - 1) * (G.number_of_nodes() - 1)) / G.degree(r)
        if L not in best or val > best[L][0]: best[L] = (val, G.number_of_nodes(), tag)
test(nx.petersen_graph(), 'petersen'); test(nx.cycle_graph(5), 'C5')
for it in range(int(sys.argv[2])):
    n = random.randint(8, 24); G = nx.k_core(girth5_graph(n, random.randint(n, 5 * n)), 2)
    if G.number_of_nodes() < 5 or not nx.is_connected(G): continue
    test(G)
for L in sorted(best): print(L, best[L])
