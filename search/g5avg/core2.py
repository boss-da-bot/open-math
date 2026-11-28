import sys, networkx as nx
for line in sys.stdin:
    line=line.strip()
    if not line: continue
    G=nx.from_graph6_bytes(line.encode()); G=nx.k_core(G,2)
    if G.number_of_nodes()==0: continue
    cc=max(nx.connected_components(G),key=len); G=G.subgraph(cc).copy()
    if G.number_of_nodes()<5 or G.number_of_nodes()>32: continue
    g=nx.girth(G)
    if g<5: continue
    print(nx.to_graph6_bytes(nx.convert_node_labels_to_integers(G),header=False).decode().strip())
