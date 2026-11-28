import networkx as nx, itertools, sys
def out(G, fn):
    G = nx.convert_node_labels_to_integers(G)
    with open(fn,'w') as f:
        f.write(f"{G.number_of_nodes()} {G.number_of_edges()}\n")
        for a,b in G.edges(): f.write(f"{a} {b}\n")
def pg_points(q):
    pts=[]
    for x in range(q):
        for y in range(q): pts.append((x,y,1))
    for x in range(q): pts.append((x,1,0))
    pts.append((1,0,0)); return pts
def polarity(q):
    P=pg_points(q); G=nx.Graph(); G.add_nodes_from(range(len(P)))
    for i,a in enumerate(P):
        for j in range(i+1,len(P)):
            b=P[j]
            if (a[0]*b[0]+a[1]*b[1]+a[2]*b[2])%q==0: G.add_edge(i,j)
    return G
def incidence(q):
    P=pg_points(q); G=nx.Graph()
    for i,a in enumerate(P):
        for j,b in enumerate(P):
            if (a[0]*b[0]+a[1]*b[1]+a[2]*b[2])%q==0: G.add_edge(('p',i),('L',j))
    return G
if __name__=='__main__':
    out(nx.petersen_graph(),'petersen.txt')
    out(nx.hoffman_singleton_graph(),'hs.txt')
    out(nx.heawood_graph(),'heawood.txt')
    for q in [2,3,5,7,11,13]:
        out(polarity(q),f'er{q}.txt'); out(incidence(q),f'inc{q}.txt')
