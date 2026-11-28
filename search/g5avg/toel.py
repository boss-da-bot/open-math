import sys, networkx as nx
# reads edge-list files (first line "n m") or g6 lines; applies 2-core + largest component; prints "n m" + edges
def out(G):
    G=nx.k_core(G,2)
    if G.number_of_nodes()==0: return
    G=G.subgraph(max(nx.connected_components(G),key=len)).copy()
    if nx.girth(G)<5 or G.number_of_nodes()>256: return
    G=nx.convert_node_labels_to_integers(G); print(G.number_of_nodes(),G.number_of_edges())
    for a,b in G.edges(): print(a,b)
for f in sys.argv[1:]:
    L=open(f).read().split('\n'); n,m=map(int,L[0].split()); G=nx.Graph(); G.add_nodes_from(range(n))
    for l in L[1:m+1]: a,b=map(int,l.split()[:2]); G.add_edge(a,b)
    out(G)
