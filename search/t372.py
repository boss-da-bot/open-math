import sys
sys.setrecursionlimit(10000)
INF=10**9
def gt(adj,n):
    # total domination number of a tree
    root=0; order=[]; par=[-1]*n; st=[root]; seen=[False]*n; seen[root]=True
    while st:
        v=st.pop(); order.append(v)
        for w in adj[v]:
            if not seen[w]: seen[w]=True; par[w]=v; st.append(w)
    dp=[None]*n
    for v in reversed(order):
        ch=[w for w in adj[v] if w!=par[v]]
        res={}
        for s in (0,1):
            # track (cost, dominated)
            cur={0:s}  # dominated flag -> cost
            for c in ch:
                nxt={}
                for d,cost in cur.items():
                    for (sc,dc),cc in dp[c].items():
                        if s==0 and dc==0: continue
                        nd=d|sc; val=cost+cc
                        if val<nxt.get(nd,INF): nxt[nd]=val
                cur=nxt
            for d,cost in cur.items(): res[(s,d)]=min(res.get((s,d),INF),cost)
        dp[v]=res
    return min(c for (s,d),c in dp[root].items() if d==1)
def nu(adj,n):
    # max matching in a tree via greedy leaves
    deg=[len(a) for a in adj]; matched=[False]*n; removed=[False]*n
    from collections import deque
    q=deque(v for v in range(n) if deg[v]<=1); m=0
    adjs=[set(a) for a in adj]
    while q:
        v=q.popleft()
        if removed[v]: continue
        removed[v]=True
        nb=[w for w in adjs[v] if not removed[w]]
        if nb:
            u=nb[0]; m+=1; removed[u]=True
            for w in adjs[u]:
                if not removed[w]:
                    adjs[w].discard(u)
                    if len(adjs[w])<=1: q.append(w)
            adjs[u]=set()
    return m
def build(m,i,k,j):
    n=m+k; adj=[[] for _ in range(n)]
    for t in range(m-1): adj[t].append(t+1); adj[t+1].append(t)
    for t in range(k-1): adj[m+t].append(m+t+1); adj[m+t+1].append(m+t)
    adj[i].append(m+j); adj[m+j].append(i)
    return n,adj
N=int(sys.argv[1]); bad=0; tight={}
for n in range(3,N+1):
  for m in range(1,n):
    k=n-m
    for i in range(m):
      for j in range(k):
        nn,adj=build(m,i,k,j)
        a=gt(adj,nn); b=nu(adj,nn)
        if b>a: bad+=1; print('CEX',m,i,k,j,b,a)
        if a==b: tight[n]=tight.get(n,0)+1
print('bad',bad); print('tight counts',tight)
