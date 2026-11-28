# Turn each rad-3 graph from chk5 (h4real.txt) into a gameH4 start state (dump_init.py format), realised
# inside the graph. Old game must never win these (they are P8-free); the new far rule should.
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
out=open(sys.argv[2],'w'); cnt=0
for line in open(sys.argv[1]):
    A=dec(line.split()[0]); n=len(A); D=[bfs(A,v) for v in range(n)]; ecc=[max(d) for d in D]
    deg=[len(x) for x in A]; t=[sum(1 for x in A[v] for y in A[v] if x<y and y in A[x]) for v in range(n)]
    a=[deg[v]-t[v] for v in range(n)]
    done=False
    for v in range(n):
        if done or ecc[v]<4: continue
        e=ecc[v]; N2=[u for u in A[v] if a[u]>=2]
        for x in range(n):
            if done or D[v][x]!=e: continue
            for p in A[v]:
                if done or D[p][x]!=e-1 or ecc[p]<4: continue
                f=ecc[p]
                for U in itertools.combinations(N2,4):
                    if any(b in A[c] for b,c in itertools.combinations(U,2)): continue
                    U=list(U)
                    if p in U: mode='u1'; U.remove(p); U=[p]+U
                    else:
                        adjp=[u for u in U if u in A[p]]
                        mode='new1' if adjp else 'new0'
                        if adjp: U.remove(adjp[0]); U=[adjp[0]]+U
                    ys=[y for y in range(n) if D[p][y]==f]
                    y=x if x in ys else ys[0]
                    verts=[v]+U+([] if mode=='u1' else [p])+([x] if x==y else [x,y])
                    idx={w:i for i,w in enumerate(verts)}
                    cen=(0, idx[x], idx[p], idx[y]); cap=(e,6,f,6)
                    adjm=[sum(1<<idx[w] for w in A[u] if w in idx) for u in verts]
                    labs=[D[c][u] for u in verts for c in (v,x,p,y)]
                    out.write(" ".join(map(str,[len(verts),4,*cen,*cap,*adjm,*labs]))+"\n"); cnt+=1; done=True; break
print(cnt)
