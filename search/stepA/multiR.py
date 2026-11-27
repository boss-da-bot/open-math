import itertools, sys
sys.setrecursionlimit(100000)
R=int(sys.argv[1]); maxr=int(sys.argv[2])
PL=2*R
def adj(k,u,v): return k.get(frozenset((u,v)))
def consistent(k,dist):
    for c,D in dist.items():
        for key,val in k.items():
            if val:
                u,v=tuple(key)
                if u in D and v in D and (D[u][0]>=D[v][1]+2 or D[v][0]>=D[u][1]+2): return False
    return True
def find_w(verts,k):
    nb={v:[u for u in verts if adj(k,u,v)==True] for v in verts}
    for a in verts:
        for b,c in itertools.combinations(nb[a],2):
            for d in nb[b]:
                if d!=a and d!=c and adj(k,d,c)==True: return ('C4',(a,b,d,c))
    best=[None]
    def ext(path,cyc):
        if best[0]: return
        if len(path)==PL:
            if not cyc: best[0]=('P',tuple(path))
            elif adj(k,path[-1],path[0])==True: best[0]=('C',tuple(path))
            return
        for u in nb[path[-1]]:
            if u in path: continue
            ok=True
            for i,w in enumerate(path[:-1]):
                if cyc and i==0 and len(path)==PL-1: continue
                if adj(k,u,w)!=False: ok=False;break
            if ok: ext(path+[u],cyc)
    for v in verts:
        ext([v],False)
        if best[0]: return best[0]
    for v in verts:
        ext([v],True)
        if best[0]: return best[0]
    return None
def bfs(verts,k,c):
    D={c:0}; fr=[c]; d=0
    while fr:
        d+=1; nf=[]
        for u in fr:
            for v in verts:
                if v not in D and adj(k,u,v): D[v]=d; nf.append(v)
        fr=nf
    return D
cnt=[0,0]
def explore(verts,k,dist,rnd,newid):
    cnt[1]+=1
    if find_w(verts,k): return 1
    unknown=[frozenset(c) for c in itertools.combinations(verts,2) if frozenset(c) not in k]
    if unknown:
        best=None
        for u in unknown:
            sc=0
            for val in (True,False):
                k2=dict(k);k2[u]=val
                if consistent(k2,dist) and not find_w(verts,k2): sc+=1
            if best is None or sc<best[0]: best=(sc,u)
            if sc==0: break
        u=best[1]; tot=0
        for val in (True,False):
            k2=dict(k);k2[u]=val
            tot+= explore(verts,k2,dist,rnd,newid) if consistent(k2,dist) else 1
        return tot
    if rnd>=maxr:
        cnt[0]+=1; return 1
    cands=[]
    for c in verts:
        D=bfs(verts,k,c)
        if len(D)==len(verts) and max(D.values())<=R-1: cands.append((c,D))
    if not cands:
        cnt[0]+=1; print('NOCENTER',rnd,len(verts),flush=True); return 1
    # prefer center with fewest identification choices
    def nchoices(D):
        I={v:((d,d) if d<=2 else (2,d)) for v,d in D.items()}
        p=1
        for i in range(1,R): p*=1+sum(1 for v in verts if I[v][0]<=i<=I[v][1])
        return p
    c,D=min(cands,key=lambda cd:nchoices(cd[1]))
    I={v:((d,d) if d<=2 else (2,d)) for v,d in D.items()}
    names=['X%d_%d'%(newid,i) for i in range(1,R+1)]
    choices=[[v for v in verts if I[v][0]<=i<=I[v][1]]+[names[i-1]] for i in range(1,R)]
    tot=0
    for combo in itertools.product(*choices):
        if len(set(combo))<len(combo): tot+=1; continue
        vs=list(verts); k2=dict(k); ok=True
        path=[c]+list(combo)+[names[R-1]]
        for x in path[1:]:
            if x not in vs: vs.append(x)
        Dn=dict(I)
        for i,x in enumerate(path): Dn[x]=(i,i)
        def setk(u,v,val):
            if u==v: return not val
            key=frozenset((u,v))
            if key in k2 and k2[key]!=val: return False
            k2[key]=val; return True
        for i in range(len(path)-1): ok=ok and setk(path[i],path[i+1],True)
        for i in range(len(path)):
            for j in range(i+2,len(path)): ok=ok and setk(path[i],path[j],False)
        dist2=dict(dist); dist2[c]=Dn
        if not ok or not consistent(k2,dist2): tot+=1; continue
        tot+=explore(vs,k2,dist2,rnd+1,newid+1)
    return tot
P=['p%d'%i for i in range(1,2*R)]
k={}
for i in range(len(P)):
    for j in range(i+1,len(P)): k[frozenset((P[i],P[j]))]=(j==i+1)
t=explore(P,k,{},0,0)
print('R',R,'rounds',maxr,'leaves',t,'fails',cnt[0],'nodes',cnt[1],flush=True)
