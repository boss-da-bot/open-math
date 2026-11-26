import networkx as nx, itertools, sys
gs=[("petersen",nx.petersen_graph()),("HS",nx.hoffman_singleton_graph())]
def er(q):
    pts=[]
    for v in itertools.product(range(q),repeat=3):
        if v==(0,0,0): continue
        # normalize: first nonzero =1
        f=next(x for x in v if x)
        inv=pow(f,q-2,q)
        w=tuple(x*inv%q for x in v)
        if w not in pts: pts.append(w)
    G=nx.Graph(); G.add_nodes_from(range(len(pts)))
    for i,j in itertools.combinations(range(len(pts)),2):
        if sum(a*b for a,b in zip(pts[i],pts[j]))%q==0: G.add_edge(i,j)
    return G
for q in [2,3,5,7]: gs.append(("ER%d"%q,er(q)))
for name,G in gs:
    G=nx.convert_node_labels_to_integers(G)
    c4=any(len(set(G[u])&set(G[v]))>=2 for u,v in itertools.combinations(G,2))
    print(name, G.number_of_nodes(), "C4" if c4 else "C4free", file=sys.stderr)
    print(nx.to_graph6_bytes(G,header=False).decode().strip())
