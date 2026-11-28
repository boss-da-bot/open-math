import sys, networkx as nx
def smax(G):
    V=list(G); s=1
    def ok(s):
        H=set(V)
        for j in range(s-1,0,-1):
            H={v for v in V if sum(1 for w in G[v] if w in H)>=j}
            if not H: return False
        return True
    while ok(s+1): s+=1
    return s
for f in sys.argv[1:]:
    L=open(f).read().split(); n,m=int(L[0]),int(L[1])
    G=nx.Graph(); G.add_edges_from((int(L[2+2*i]),int(L[3+2*i])) for i in range(m))
    print(f,'n',n,'avgdeg %.2f'%(2*m/n),'need(2+avg) %.2f'%(2+2*m/n),'smax',smax(G),'delta',min(d for _,d in G.degree()))
