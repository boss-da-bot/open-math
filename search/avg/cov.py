# coverage of proven Lean bounds on larger C4-free graphs (edge-list files)
import sys, itertools, networkx as nx
def lam(G,v):
    H=G.subgraph(G[v]); # matching plus isolated in C4-free graphs
    return len(H) - H.number_of_edges()
def degen(G):
    return max(nx.core_number(G).values())
for f in sys.argv[1:]:
    L=open(f).read().split(); n,m=int(L[0]),int(L[1]); G=nx.Graph(); G.add_nodes_from(range(n))
    for i in range(m): G.add_edge(int(L[2+2*i]),int(L[3+2*i]))
    if not nx.is_connected(G): print(f,'disconnected'); continue
    ecc=nx.eccentricity(G); r=min(ecc.values()); D=max(ecc.values()); d=min(dict(G.degree).values()); k=degen(G)
    l=sum(lam(G,v) for v in G)/n
    b=[('l<=4',l<=4),('chung',r+l<=2*r-1),('d+2',r+l<=d+2),('k+2 (new)',r+l<=k+2),('rad+ceil(d/2)',r>=2 and l<=(d+1)//2),('d+ceil(r/2)',2<=r<=d and r+l<=d+(r+1)//2),('diam+ceil(d/2) (new)',D>=2 and r+l<=D+1+(d-1)//2),('d+ceil(min(D,d)/2) (new)',min(D,d)>=2 and r+l<=d+1+(min(D,d)-1)//2)]
    print(f.split('/')[-1],'n',n,'rad',r,'diam',D,'delta',d,'degen',k,'l %.2f'%l,'covered by:',[x for x,ok in b if ok] or 'NONE')
