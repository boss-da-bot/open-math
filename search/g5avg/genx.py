import random, sys, networkx as nx
random.seed(int(sys.argv[1])); cnt=int(sys.argv[2]); out=[]
def ok(G,a,b):
    if a==b or G.has_edge(a,b): return False
    try: return nx.shortest_path_length(G,a,b)>3
    except nx.NetworkXNoPath: return True
while len(out)<cnt:
    typ=random.randint(0,3); n=random.randint(10,32)
    G=nx.Graph(); G.add_node(0)
    if typ==0:  # hub + path/forest + cross edges to hub's neighbours
        d=random.randint(2,7); U=list(range(1,d+1)); [G.add_edge(0,u) for u in U]
        rest=list(range(d+1,n))
        for i in range(1,len(rest)):
            j=random.randint(max(0,i-random.choice([1,1,2,4])),i-1); G.add_edge(rest[j],rest[i])
        if rest: G.add_edge(rest[0],random.choice(U))
        for z in rest:
            if random.random()<0.8:
                u=random.choice(U)
                if ok(G,z,u): G.add_edge(z,u)
        for _ in range(random.randint(0,n)):
            a,b=random.sample(rest,2) if len(rest)>1 else (0,0)
            if ok(G,a,b): G.add_edge(a,b)
    elif typ==1: # radius-2 style: centre, parents, classes, random girth5 edges in layer 2
        D=random.randint(2,6); t=max(1,(n-1-D)//D); par=list(range(1,D+1)); [G.add_edge(0,x) for x in par]
        k=D+1; L2=[]
        for x in par:
            for _ in range(t):
                G.add_edge(x,k); L2.append(k); k+=1
        for _ in range(random.randint(0,4*len(L2))):
            a,b=random.sample(L2,2)
            if ok(G,a,b): G.add_edge(a,b)
    else: # skewed random
        G.add_nodes_from(range(n)); w=[random.random()**random.choice([1,3,6]) for _ in range(n)]
        for _ in range(random.randint(n,8*n)):
            a,b=random.choices(range(n),weights=w,k=2)
            if ok(G,a,b): G.add_edge(a,b)
    if G.number_of_nodes()<2 or not nx.is_connected(G): 
        if G.number_of_nodes()>1:
            cc=max(nx.connected_components(G),key=len); G=G.subgraph(cc).copy()
        if G.number_of_nodes()<4: continue
    G=nx.convert_node_labels_to_integers(G)
    if G.number_of_nodes()>32: continue
    out.append(nx.to_graph6_bytes(G,header=False).decode().strip())
print("\n".join(out))
