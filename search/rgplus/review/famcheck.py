# Referee check: for each rad-2 family graph, verify girth>=5, radius 2, and find an explicit induced path
# with >= avgdeg + 2 vertices (independent of the paper proofs), plus check the Theorem R2 hypotheses.
import sys, random, math, itertools, collections
def load(fn):
    with open(fn) as f:
        n,m=map(int,f.readline().split())
        adj=[set() for _ in range(n)]
        for _ in range(m):
            a,b=map(int,f.readline().split()); adj[a].add(b); adj[b].add(a)
    return n,adj
def bfs(adj,s):
    d={s:0}; q=collections.deque([s])
    while q:
        u=q.popleft()
        for v in adj[u]:
            if v not in d: d[v]=d[u]+1; q.append(v)
    return d
def girth5(adj):
    for u in range(len(adj)):
        for v in adj[u]:
            if adj[u]&adj[v]: return False
        for v in adj[u]:
            for w in adj[u]:
                if v<w and len(adj[v]&adj[w])>1: return False
    return True
def is_induced_path(adj,P):
    S=set(P)
    for i,u in enumerate(P):
        for j,v in enumerate(P):
            if j>i+1 and v in adj[u]: return False
        if i+1<len(P) and P[i+1] not in adj[u]: return False
    return len(S)==len(P)
def greedy_path(adj,target,tries=20000,seed=1):
    rnd=random.Random(seed); n=len(adj)
    best=[]
    for t in range(tries):
        s=rnd.randrange(n); P=[s]; blocked=set([s])
        while True:
            last=P[-1]
            cand=[v for v in adj[last] if v not in blocked]
            if not cand: break
            v=rnd.choice(cand)
            blocked|=adj[last]; blocked.add(v); P.append(v)
        if len(P)>len(best): best=P
        if len(best)>=target: break
    return best
for fn in sys.argv[1:]:
    n,adj=load(fn); m=sum(map(len,adj))//2; a=2*m/n
    ecc=[max(bfs(adj,v).values()) for v in range(n)]
    target=math.ceil(a+2-1e-12)
    P=greedy_path(adj,target)
    print(f"{fn}: n={n} m={m} avgdeg={a:.3f} girth>=5:{girth5(adj)} rad={min(ecc)} mindeg={min(map(len,adj))} "
          f"target={target} found induced path len {len(P)} valid={is_induced_path(adj,P)} -> 133 {'OK' if len(P)>=a+2 else 'NOT SHOWN'}")
