# Closure test for candidate 6/7 on a big graph at given roots: F(G,x) <= 1 + max_u F(G_u,u)
# F = max(ecc(x)+1, [c6] ceil((2m+2)/n), RH term: H = 2-core component of x; if deg_H(x) >= ceil(avgdeg H): ceil(avgdeg H)+1, [c6] ceil((2m_H+2)/n_H))
import sys, math, networkx as nx
def cq(a,b): return -(-a//b)
def F(G,x,c):
    n=G.number_of_nodes()
    if n==1: return 1
    best=nx.eccentricity(G,x)+1; m=G.number_of_edges()
    if c==6: best=max(best,cq(2*m+2,n))
    H=nx.k_core(G,2)
    if x in H:
        H=H.subgraph(nx.node_connected_component(H,x)); nh=H.number_of_nodes(); mh=H.number_of_edges(); D=cq(2*mh,nh)
        if H.degree(x)>=D: best=max(best,D+1)
        if c==6: best=max(best,cq(2*mh+2,nh))
    return best
G=nx.read_edgelist(sys.argv[1],nodetype=int); c=int(sys.argv[2]); roots=[int(r) for r in sys.argv[3:]] if len(sys.argv)>3 else None
if roots is None:
    roots=sorted(G.nodes(),key=lambda v:-G.degree(v))[:3]
for x in roots:
    fx=F(G,x,c); best=0; arg=None
    for u in G[x]:
        H=G.copy(); H.remove_nodes_from([x]+[w for w in G[x] if w!=u]); Cu=H.subgraph(nx.node_connected_component(H,u)).copy()
        f=F(Cu,u,c)
        if f>best: best=f; arg=u
    print('root',x,'deg',G.degree(x),'F',fx,'1+max',1+best,'via u',arg,'OK' if fx<=1+best else 'CLOSURE FAILS', flush=True)
