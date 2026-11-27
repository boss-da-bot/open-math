# Explorer for the core lemma: C4-free, induced-P6-free, no cheap vertex => no vertex with 4 independent nbrs.
import itertools, sys
sys.setrecursionlimit(100000)
MAXV=int(sys.argv[1]); PL=int(sys.argv[5]) if len(sys.argv)>5 else 6; PAIR=int(sys.argv[6]) if len(sys.argv)>6 else 0; TF=int(sys.argv[2]); NEWEST=int(sys.argv[4]) if len(sys.argv)>4 else 0
def key(u,v): return (u,v) if u<v else (v,u)
class St:
    def __init__(s,n,k): s.n=n; s.k=k
def nbrs(st,u): return [v for v in range(st.n) if v!=u and st.k.get(key(u,v))==True]
def find_bad(st):
    n=st.n; k=st.k
    nb=[nbrs(st,u) for u in range(n)]
    for a in range(n):
        for b,c in itertools.combinations(nb[a],2):
            for d in nb[b]:
                if d!=a and d!=c and k.get(key(d,c))==True: return ('C4',(a,b,d,c))
    if TF:
        for a in range(n):
            for b,c in itertools.combinations(nb[a],2):
                if k.get(key(b,c))==True: return ('C3',(a,b,c))
    res=[None]
    def ext(path):
        if res[0]: return
        if len(path)==PL: res[0]=('P',tuple(path)); return
        for u in nb[path[-1]]:
            if u in path: continue
            if all(k.get(key(u,w))==False for w in path[:-1]): ext(path+[u])
    for v in range(n):
        ext([v])
        if res[0]: return res[0]
    return None
def decided(st,w): return all(key(w,v) in st.k for v in range(st.n) if v!=w)
def demand(st,w):
    if not decided(st,w): return None
    KN=nbrs(st,w)
    tri=[(a,b) for a,b in itertools.combinations(KN,2) if st.k.get(key(a,b))==True]
    if len(KN)<=1: return ('h1',KN)
    if len(tri)>=1 and len(KN)<=3: return ('h2',KN,tri[0])
    if len(tri)>=2 and len(KN)<=4: return ('h3',KN,tri[0],tri[1])
    if len(tri)>=3 and len(KN)<=6: return ('h3b',)
    if PAIR and len(KN)==2:
        for y in KN:
            if decided(st,y) and len(nbrs(st,y))==2: return ('h4',w,y)
    return None
stats=[0,0]
def explore(st,depth=0):
    stats[1]+=1
    if find_bad(st): return True
    unknown=[(u,v) for u in range(st.n) for v in range(u+1,st.n) if (u,v) not in st.k]
    for p in unknown:
        for val in (True,False):
            k2=dict(st.k); k2[p]=val
            if find_bad(St(st.n,k2)):
                k3=dict(st.k); k3[p]=not val
                return explore(St(st.n,k3),depth)
    for w in (range(st.n-1,-1,-1) if NEWEST else range(st.n)):
        d=demand(st,w)
        if d:
            if st.n>=MAXV: stats[0]+=1; print('DEPTH',st.n,sorted(p for p,v in st.k.items() if v),flush=True); return False
            if d[0]=='h4':
                ok=True
                for ww in (d[1],d[2]):
                    x=st.n; k2=dict(st.k); k2[key(ww,x)]=True
                    ok = explore(St(st.n+1,k2),depth+1) and ok
                return ok
            x=st.n; k2=dict(st.k); k2[key(w,x)]=True
            return explore(St(st.n+1,k2),depth+1)
    if not unknown:
        stats[0]+=1; print('FAIL',st.n,sorted(p for p,v in st.k.items() if v),flush=True); return False
    def unk(w): return sum(1 for v in range(st.n) if v!=w and key(w,v) not in st.k)
    w=min((w for w in range(st.n) if unk(w)>0), key=unk)
    p=next(q for q in unknown if w in q)
    ok=True
    for val in (True,False):
        k2=dict(st.k); k2[p]=val
        ok = explore(St(st.n,k2),depth) and ok
        if not ok and stats[0]>3: return False
    return ok
START=sys.argv[3] if len(sys.argv)>3 else 'A4'
k={}
if START=='A5':
    for i in range(1,6): k[key(0,i)]=True
    for i,j in itertools.combinations(range(1,6),2): k[key(i,j)]=False
    r=explore(St(6,k))
elif START=='A4':
    for i in range(1,5): k[key(0,i)]=True
    for i,j in itertools.combinations(range(1,5),2): k[key(i,j)]=False
    r=explore(St(5,k))
else:
    k={(0,1):True,(0,2):True,(1,2):True}
    r=explore(St(3,k))
print('result',r,'fails',stats[0],'nodes',stats[1])
