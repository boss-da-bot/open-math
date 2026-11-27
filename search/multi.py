import itertools, sys, pickle
from gen import find_w, adj, consistent
sys.setrecursionlimit(10000)
def truedist(verts,k,c):
    D={c:0}
    for v in verts:
        if v==c: continue
        if adj(k,c,v): D[v]=1
    for v in verts:
        if v in D: continue
        if any(adj(k,c,u) and adj(k,u,v) for u in verts): D[v]=2
    return D
cnt=[0]
def explore(verts,k,dist,rnd,maxr,newid):
    w=find_w(verts,k)
    if w: return ('leaf',w)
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
        u=best[1]
        out=['split',tuple(sorted(u))]
        for val in (True,False):
            k2=dict(k);k2[u]=val
            out.append(('dist',) if not consistent(k2,dist) else explore(verts,k2,dist,rnd,maxr,newid))
        return tuple(out)
    if rnd>=maxr:
        cnt[0]+=1
        return ('FAIL',sorted(tuple(sorted(x)) for x,v in k.items() if v))
    # choose center with all within 2
    cands=[c for c in verts if len(truedist(verts,k,c))==len(verts)]
    if not cands:
        cnt[0]+=1
        return ('FAIL-nocenter',sorted(tuple(sorted(x)) for x,v in k.items() if v))
    # prefer center with fewest options
    c=cands[0]
    D=truedist(verts,k,c)
    N1=[v for v in verts if D[v]==1]; N2=[v for v in verts if D[v]==2]
    A_new='A%d'%newid; B_new='B%d'%newid; z='z%d'%newid
    branches=[]
    for A in N1+[A_new]:
        for B in N2+[B_new]:
            vs=list(verts)
            if A==A_new: vs.append(A)
            if B==B_new: vs.append(B)
            vs.append(z)
            k2=dict(k); ok=True
            def setk(u,v,val):
                if u==v: return not val
                key=frozenset((u,v))
                if key in k2 and k2[key]!=val: return False
                k2[key]=val; return True
            ok=setk(A,c,True) and setk(B,A,True) and setk(z,B,True) and setk(B,c,False)
            Dn=dict(D); Dn.update({A:1,B:2,z:3})
            for u in vs:
                if u!=z and Dn.get(u,9)<=1: ok=ok and setk(z,u,False)
            dist2=dict(dist); dist2[c]=Dn
            if not ok or not consistent(k2,dist2):
                branches.append(((A,B),('impossible',))); continue
            branches.append(((A,B),explore(vs,k2,dist2,rnd+1,maxr,newid+1)))
    return ('round',c,branches)
def leaves(t):
    if t[0]=='split': return leaves(t[2])+leaves(t[3])
    if t[0]=='round': return sum(leaves(b) for _,b in t[2])
    return 1
# initial: P5 + center p3 with y at distance 3, as round 0 equivalently: start from P5 alone, center p3
verts=['p1','p2','p3','p4','p5']
k={}
for i in range(5):
    for j in range(i+1,5): k[frozenset((verts[i],verts[j]))]=(j==i+1)
maxr=int(sys.argv[1])
t=explore(verts,k,{},0,maxr,0)
print('rounds',maxr,'leaves',leaves(t),'fails',cnt[0])
pickle.dump(t,open('multi%d.pkl'%maxr,'wb'))
def showfails(t,path=()):
    if t[0]=='split':
        showfails(t[2],path); showfails(t[3],path)
    elif t[0]=='round':
        for ab,b in t[2]: showfails(b,path+((t[1],ab),))
    elif t[0].startswith('FAIL'):
        print(t[0],path,t[1])
showfails(t)
