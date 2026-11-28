# Tests the Gemini r9_g5 discharging lemmas on graphs from chk4 (C4-free, rad >= 4, no induced P8).
import sys, itertools
from collections import deque
def dec(s):
    n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        v=ord(ch)-63; bits+=[(v>>(5-i))&1 for i in range(6)]
    A=[set() for _ in range(n)]; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: A[i].add(j); A[j].add(i)
            k+=1
    return A
def bfs(A,s):
    d=[-1]*len(A); d[s]=0; q=deque([s])
    while q:
        x=q.popleft()
        for y in A[x]:
            if d[y]<0: d[y]=d[x]+1; q.append(y)
    return d
stats=dict(graphs=0, heavy=0, L1viol=0, L2viol=0, maxch1=-99, maxl=0)
for line in sys.stdin:
    if not line.startswith("SEL"): continue
    s=line.split()[1]; A=dec(s); n=len(A); stats['graphs']+=1
    deg=[len(a) for a in A]
    t=[sum(1 for x in A[v] for y in A[v] if x<y and y in A[x]) for v in range(n)]
    a=[deg[v]-t[v] for v in range(n)]
    stats['maxl']=max(stats['maxl'], sum(a)/n)
    ch=[a[v]-3 for v in range(n)]
    for u in range(n):
        if a[u]==1:
            if deg[u]==1: (w,)=A[u]; ch[u]+=2; ch[w]-=2
            else:
                for w in A[u]: ch[u]+=1; ch[w]-=1
    D=[bfs(A,v) for v in range(n)]
    heavy=[v for v in range(n) if ch[v]>0]
    stats['heavy']+=len(heavy); stats['maxch1']=max(stats['maxch1'], max(ch))
    for v,w in itertools.combinations(heavy,2):
        if D[v][w]==3: stats['L1viol']+=1
    for v in heavy:
        N2=[u for u in A[v] if a[u]>=2]
        # maximum independent sets of G[N2] (a matching): one endpoint per edge
        comps=[]; seen=set()
        for u in N2:
            if u in seen: continue
            m=[x for x in A[u] if x in N2]
            if m: comps.append((u,m[0])); seen|={u,m[0]}
            else: comps.append((u,)); seen.add(u)
        for choice in itertools.product(*comps):
            I=set(choice)
            for x in range(n):
                if D[v][x]!=4: continue
                v1s=[y for y in A[v] if D[y][x]==3]
                for v1 in v1s:
                    U=[u for u in I if u!=v1 and u not in A[v1]]
                    bad=[u for u in U if ch[u]>=0 and not any(ch[w]<0 for w in A[u] if w!=v and w not in A[v])]
                    if len(bad)>2: stats['L2viol']+=1
print(stats)
