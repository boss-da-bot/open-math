# build a girth>=5 graph refuting closure of F(G,v)=max(ecc(v)+1,(2m+2)/n)
import random, networkx as nx, sys
random.seed(int(sys.argv[1])); NC=int(sys.argv[2]); tries=int(sys.argv[3]); d=int(sys.argv[4])
C=nx.empty_graph(NC)
def far(G,a,b,k=3):
    try: return nx.shortest_path_length(G,a,b)>k
    except nx.NetworkXNoPath: return True
for _ in range(tries):
    a,b=random.sample(range(NC),2)
    if not C.has_edge(a,b) and far(C,a,b): C.add_edge(a,b)
G=C.copy(); v='v'; U=[('u',i) for i in range(d)]
for u in U: G.add_edge(v,u)
order=list(range(NC)); random.shuffle(order)
for z in order:
    for u in random.sample(U,len(U)):
        # adding z-u keeps girth>=5 iff dist(z,u)>3
        if far(G,z,u): G.add_edge(z,u); break
assert nx.is_connected(G)
print('girth',nx.girth(G))
n=G.number_of_nodes(); m=G.number_of_edges()
F=lambda H,x: max(nx.eccentricity(H,x)+1,(2*H.number_of_edges()+2)/H.number_of_nodes()) if H.number_of_nodes()>1 else 1
Fv=F(G,v); best=0
for u in U:
    H=G.copy(); H.remove_nodes_from([v]+[w for w in U if w!=u])
    Cu=H.subgraph(nx.node_connected_component(H,u)).copy()
    best=max(best,F(Cu,u)); 
print('n',n,'m',m,'avgdeg %.3f'%(2*m/n),'F(G,v) %.3f'%Fv,'ecc(v)',nx.eccentricity(G,v),'1+max_u F(G_u,u) %.3f'%(1+best), 'CLOSURE FAILS' if Fv>1+best+1e-9 else 'closure ok')
nx.write_edgelist(nx.convert_node_labels_to_integers(G),'closbig_%s.edges'%sys.argv[1],data=False)
