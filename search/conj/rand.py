# Random C4-free graphs: greedy random edge insertion avoiding C4 (opt. triangles), various n and densities,
# plus "long" variants (edges restricted to near positions on a cycle/path to force large radius).
import random, sys, networkx as nx
seed=int(sys.argv[1]); cnt=int(sys.argv[2]); random.seed(seed)
def gen(n,tf,mode,stop):
    adj=[set() for _ in range(n)]
    pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
    if mode=='band':
        w=random.randint(2,6); pairs=[(i,j) for (i,j) in pairs if min(j-i,n-(j-i))<=w]
    random.shuffle(pairs); m=0
    for (i,j) in pairs:
        if m>=stop: break
        # adding ij creates C4 iff exists a in N(i), b in N(j) with a~b (a!=j,b!=i,a!=b) or i,j have >=2 common nbrs... 
        if len(adj[i]&adj[j])>=1 and tf: continue
        bad=False
        if len((adj[i]&adj[j]))>=2: bad=True
        if not bad:
            for a in adj[i]:
                if a==j: continue
                if (adj[a]&adj[j])-{i}: bad=True;break
        if bad: continue
        adj[i].add(j); adj[j].add(i); m+=1
    G=nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from((i,j) for i in range(n) for j in adj[i] if i<j)
    return G
out=sys.stdout
for t in range(cnt):
    n=random.randint(15,60); tf=random.random()<0.5; mode=random.choice(['all','band','band'])
    stop=random.randint(n,4*n)
    G=gen(n,tf,mode,stop)
    if not nx.is_connected(G): G=G.subgraph(max(nx.connected_components(G),key=len)).copy(); G=nx.convert_node_labels_to_integers(G)
    if G.number_of_nodes()<5: continue
    # optionally strip leaves to raise min degree (k-core)
    if random.random()<0.5:
        H=nx.k_core(G,random.choice([2,3]))
        if H.number_of_nodes()>=5 and nx.is_connected(H): G=nx.convert_node_labels_to_integers(H)
    out.write(nx.to_graph6_bytes(G,header=False).decode())
