import random, sys, networkx as nx
from collections import deque
random.seed(int(sys.argv[1])); NC=int(sys.argv[2]); avg=float(sys.argv[3]); d=int(sys.argv[4])
adj=[set() for _ in range(NC)]
def dist_gt3(a,b):
    # BFS from a up to depth 3
    seen={a}; fr=[a]
    for _ in range(3):
        nf=[]
        for x in fr:
            for y in adj[x]:
                if y==b: return False
                if y not in seen: seen.add(y); nf.append(y)
        fr=nf
    return True
target=int(avg*NC/2); e=0; t=0
while e<target and t<50*target:
    t+=1; a,b=random.randrange(NC),random.randrange(NC)
    if a!=b and b not in adj[a] and dist_gt3(a,b): adj[a].add(b); adj[b].add(a); e+=1
# ball2
att={}
order=list(range(NC)); random.shuffle(order)
for z in order:
    ball={z}|adj[z]|{w for y in adj[z] for w in adj[y]}
    used={att[w] for w in ball if w in att}
    free=[u for u in range(d) if u not in used]
    if free: att[z]=random.choice(free)
G=nx.Graph()
for a in range(NC):
    for b in adj[a]:
        if a<b: G.add_edge(a,b)
for u in range(d): G.add_edge('v',('u',u))
for z,u in att.items(): G.add_edge(z,('u',u))
G=G.subgraph(nx.node_connected_component(G,'v')).copy()
print('girth',nx.girth(G),'n',G.number_of_nodes(),'m',G.number_of_edges(),'attached',len(att),'C avg %.2f'%(2*e/NC))
F=lambda H,x: max(nx.eccentricity(H,x)+1,(2*H.number_of_edges()+2)/H.number_of_nodes()) if H.number_of_nodes()>1 else 1
Fv=F(G,'v'); best=0; arg=None
for u in range(d):
    H=G.copy(); H.remove_nodes_from(['v']+[('u',w) for w in range(d) if w!=u])
    Cu=H.subgraph(nx.node_connected_component(H,('u',u))).copy()
    f=F(Cu,('u',u))
    if f>best: best=f; arg=(nx.eccentricity(Cu,('u',u)), 2*Cu.number_of_edges()/Cu.number_of_nodes())
print('F(G,v) %.3f (ecc %d, (2m+2)/n %.3f)  1+max F(G_u,u) %.3f  best branch ecc %d dens %.3f  %s'%(Fv,nx.eccentricity(G,'v'),(2*G.number_of_edges()+2)/G.number_of_nodes(),1+best,arg[0],arg[1],'CLOSURE FAILS' if Fv>1+best+1e-9 else 'ok'))
nx.write_edgelist(nx.convert_node_labels_to_integers(G),'closbig2_%s.edges'%sys.argv[1],data=False)
