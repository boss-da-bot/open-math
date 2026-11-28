# random girth>=5 graphs (triangle- and C4-free process), optional biregular-ish, write edge lists
import sys, random, networkx as nx
def g5_process(n, seed, maxdeg=None):
    rnd=random.Random(seed); adj=[set() for _ in range(n)]
    pairs=[(i,j) for i in range(n) for j in range(i+1,n)]; rnd.shuffle(pairs)
    changed=True
    while changed:
        changed=False
        for i,j in pairs:
            if j in adj[i]: continue
            if maxdeg and (len(adj[i])>=maxdeg[i] or len(adj[j])>=maxdeg[j]): continue
            # dist(i,j) >= 4 needed: no common nbr, no edge between N(i),N(j)
            if adj[i]&adj[j]: continue
            if any(adj[x]&adj[j] for x in adj[i]): continue
            adj[i].add(j); adj[j].add(i); changed=True
    G=nx.Graph(); G.add_nodes_from(range(n))
    for i in range(n):
        for j in adj[i]:
            if i<j: G.add_edge(i,j)
    return G
def write(G,f):
    G=nx.convert_node_labels_to_integers(G)
    open(f,'w').write(f"{G.number_of_nodes()} {G.number_of_edges()}\n"+"".join(f"{a} {b}\n" for a,b in G.edges()))
if __name__=='__main__':
    kind=sys.argv[1]; n=int(sys.argv[2]); seed=int(sys.argv[3]); out=sys.argv[4]
    if kind=='g5': G=g5_process(n,seed)
    elif kind=='bi':  # two-degree target: first a vertices capped at degree A, rest at degree B
        A,B=int(sys.argv[5]),int(sys.argv[6]); na=int(sys.argv[7])
        G=g5_process(n,seed,[A]*na+[B]*(n-na))
    elif kind=='core':
        G=g5_process(n,seed); k=int(sys.argv[5]); G=nx.k_core(G,k)
    if not nx.is_connected(G): G=G.subgraph(max(nx.connected_components(G),key=len)).copy()
    write(G,out)
