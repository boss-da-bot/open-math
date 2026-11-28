import random, sys, networkx as nx
def girth5_ok(G,a,b):
    if a==b or G.has_edge(a,b): return False
    # adding ab creates cycle length <=4 iff dist(a,b)<=3
    try: return nx.shortest_path_length(G,a,b)>3
    except nx.NetworkXNoPath: return True
random.seed(int(sys.argv[2])); N=int(sys.argv[1]); out=[]
for it in range(int(sys.argv[3])):
    n=random.randint(12,N); G=nx.empty_graph(n)
    # skewed degrees: weights
    w=[random.random()**random.choice([1,2,4]) for _ in range(n)]
    tries=random.randint(n,6*n)
    for _ in range(tries):
        a,b=random.choices(range(n),weights=w,k=2)
        if girth5_ok(G,a,b): G.add_edge(a,b)
    if not nx.is_connected(G):
        cc=max(nx.connected_components(G),key=len); G=nx.convert_node_labels_to_integers(G.subgraph(cc).copy())
    if G.number_of_nodes()>=6: out.append(nx.to_graph6_bytes(G,header=False).decode().strip())
print("\n".join(out))
