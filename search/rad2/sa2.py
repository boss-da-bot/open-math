# SA over connected C4-free graphs with radius exactly R, maximise gap = l - max(4, delta, degeneracy, floor(avgdeg/2)+1)
import sys, random, math
n=int(sys.argv[1]); seed=int(sys.argv[2]); iters=int(sys.argv[3]); R=int(sys.argv[4]) if len(sys.argv)>4 else 2
rnd=random.Random(seed)
adj=[0]*n
def has_c4_edge(a,b):
    # adding edge a-b creates C4 iff exists x~a, y~b, x~y with x!=b,y!=a,x!=y  or common nbr pair: a,b have >=... C4 through ab: a-b-y-x-a
    A=adj[a]&~(1<<b); B=adj[b]&~(1<<a)
    x=A
    while x:
        lb=x&-x; i=lb.bit_length()-1; x^=lb
        if adj[i]&B&~(1<<i): return True
    return False
def common(a,b): return bin(adj[a]&adj[b]).count('1')
def can_add(a,b):
    if has_c4_edge(a,b): return False
    return True
def stats():
    # connected, radius, l, delta, degeneracy, avgdeg
    ecc=[]
    for s in range(n):
        seen=1<<s; fr=seen; d=0
        while True:
            nf=0; m=fr
            while m:
                lb=m&-m; i=lb.bit_length()-1; m^=lb; nf|=adj[i]
            nf&=~seen
            if not nf: break
            seen|=nf; fr=nf; d+=1
        if seen!=(1<<n)-1: return None
        ecc.append(d)
    rad=min(ecc)
    deg=[bin(a).count('1') for a in adj]
    lam=[]
    for v in range(n):
        N=adj[v]; e=0; m=N
        while m:
            lb=m&-m; i=lb.bit_length()-1; m^=lb; e+=bin(adj[i]&N).count('1')
        lam.append(deg[v]-e//2)
    l=sum(lam)/n; ad=sum(deg)/n
    alive=(1<<n)-1; k=0
    while alive:
        best=None;bd=99
        m=alive
        while m:
            lb=m&-m; i=lb.bit_length()-1; m^=lb; dg=bin(adj[i]&alive).count('1')
            if dg<bd: bd=dg;best=i
        k=max(k,bd); alive&=~(1<<best)
    return rad,l,min(deg),k,ad,max(ecc)
def score(st):
    if st is None: return -99
    rad,l,dl,k,ad,D=st
    gap=l-max(4,dl,k,math.floor(ad/2)+1)
    return gap - 3*abs(rad-R)
# start: random C4-free
for _ in range(n*3):
    a,b=rnd.sample(range(n),2)
    if not adj[a]>>b&1 and can_add(a,b): adj[a]|=1<<b; adj[b]|=1<<a
cur=score(stats()); best=cur; bestg=None
T=1.0
for it in range(iters):
    a,b=rnd.sample(range(n),2)
    if adj[a]>>b&1:
        adj[a]&=~(1<<b); adj[b]&=~(1<<a); undo=lambda: (adj.__setitem__(a,adj[a]|1<<b),adj.__setitem__(b,adj[b]|1<<a))
    else:
        if not can_add(a,b): continue
        adj[a]|=1<<b; adj[b]|=1<<a; undo=lambda: (adj.__setitem__(a,adj[a]&~(1<<b)),adj.__setitem__(b,adj[b]&~(1<<a)))
    st=stats(); s=score(st)
    if s>=cur or rnd.random()<math.exp((s-cur)/T): cur=s
    else: undo()
    if cur>best and st and st[0]==R:
        best=cur; bestg=(list(adj),st)
    T=max(0.02,1.0*(1-it/iters))
if bestg:
    A,st=bestg
    E=[(i,j) for i in range(n) for j in range(i+1,n) if A[i]>>j&1]
    print("best gap %.3f rad %d l %.3f delta %d degen %d avgdeg %.2f diam %d"%(best,st[0],st[1],st[2],st[3],st[4],st[5]))
    print("EDGES",n,len(E)," ".join(f"{i}-{j}" for i,j in E))
else: print("none")
