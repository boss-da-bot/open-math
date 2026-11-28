# long girth>=5 graphs: blocks on a path, edges only within/adjacent blocks; then k-core. args: blocks size seed k out
import sys, random, networkx as nx
B,S,seed,k,out=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5]
rnd=random.Random(seed); n=B*S; adj=[set() for _ in range(n)]
pairs=[(i,j) for i in range(n) for j in range(i+1,n) if abs(i//S-j//S)<=1]; rnd.shuffle(pairs)
for _ in range(3):
    for i,j in pairs:
        if j in adj[i] or adj[i]&adj[j] or any(adj[x]&adj[j] for x in adj[i]): continue
        adj[i].add(j); adj[j].add(i)
G=nx.Graph(); G.add_edges_from((i,j) for i in range(n) for j in adj[i] if i<j); G=nx.k_core(G,k)
G=G.subgraph(max(nx.connected_components(G),key=len)).copy(); G=nx.convert_node_labels_to_integers(G)
open(out,'w').write(f"{G.number_of_nodes()} {G.number_of_edges()}\n"+"".join(f"{a} {b}\n" for a,b in G.edges()))
lam=lambda v: G.degree(v)  # girth 5: lambda = deg
print(out,'n',G.number_of_nodes(),'rad',nx.radius(G),'diam',nx.diameter(G),'delta',min(d for _,d in G.degree),'l %.2f'%(2*G.number_of_edges()/G.number_of_nodes()),'girth',nx.girth(G))
