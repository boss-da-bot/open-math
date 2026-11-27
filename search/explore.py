import itertools, sys
# vertices
V=['p1','p2','p3','p4','p5','a','b','y']
def run(ident):
    # ident: dict mapping a->'p2' etc
    rep=lambda v: ident.get(v,v)
    verts=sorted(set(rep(v) for v in V),key=V.index)
    known={}
    def setk(u,v,val):
        u,v=rep(u),rep(v)
        if u==v: 
            if val: raise Exception('loop')
            return
        k=frozenset((u,v))
        if k in known and known[k]!=val: raise Exception('conflict %s %s'%(u,v))
        known[k]=val
    P=['p1','p2','p3','p4','p5']
    for i in range(5):
        for j in range(i+1,5):
            setk(P[i],P[j], j==i+1)
    setk('a','p3',True); setk('b','a',True); setk('b','p3',False); setk('y','b',True)
    setk('y','p3',False)
    for u in ['p2','p4','a']: setk('y',u,False)
    # layer constraints: p3 vs L2 nonadj done (p1,p5 by P, b), L1 vs L3 done
    unknown=[frozenset(c) for c in itertools.combinations(verts,2) if frozenset(c) not in known]
    return verts,known,unknown
def adj(k,u,v): return k.get(frozenset((u,v)))
def witnesses(verts,k):
    # return list of (type, tuple, needed pairs)
    W=[]
    for q in itertools.permutations(verts,4):
        a,b,c,d=q
        if a!=min(q): continue
        if all(adj(k,x,y)==True for x,y in [(a,b),(b,c),(c,d),(d,a)]):
            W.append(('C4',q))
    for q in itertools.permutations(verts,6):
        if q[0]>q[-1]: continue
        ok=True
        for i in range(6):
            for j in range(i+1,6):
                if adj(k,q[i],q[j])!=(j==i+1): ok=False;break
            if not ok:break
        if ok: W.append(('P6',q))
    for q in itertools.permutations(verts,6):
        if q[0]!=min(q): continue
        ok=True
        for i in range(6):
            for j in range(i+1,6):
                cyc = (j==i+1) or (i==0 and j==5)
                if adj(k,q[i],q[j])!=cyc: ok=False;break
            if not ok:break
        if ok: W.append(('C6',q)); 
    return W
def build(verts,known,unknown,depth=0):
    W=witnesses(verts,known)
    if W:
        # prefer C4, then P6, then C6
        W.sort(key=lambda w: {'C4':0,'P6':1,'C6':2}[w[0]])
        return ('leaf',W[0])
    if not unknown: return ('FAIL',dict(known))
    # choose split minimizing max subtree size: greedy heuristic: try each, count leaves (shallow)
    best=None
    for u in unknown:
        sc=0
        for val in (True,False):
            k2=dict(known); k2[u]=val
            sc+= 0 if witnesses(verts,k2) else 1
        if best is None or sc<best[0]: best=(sc,u)
    u=best[1]
    rest=[x for x in unknown if x!=u]
    k1=dict(known);k1[u]=True
    k0=dict(known);k0[u]=False
    return ('split',tuple(sorted(u,key=V.index)),build(verts,k1,rest,depth+1),build(verts,k0,rest,depth+1))
def count(t):
    if t[0]=='leaf': return 1
    if t[0]=='FAIL': return 1
    return count(t[2])+count(t[3])
def fails(t):
    if t[0]=='FAIL': return [t[1]]
    if t[0]=='leaf': return []
    return fails(t[2])+fails(t[3])
if __name__=='__main__':
    import pickle
    res={}
    for name,ident in [('new',{}),('a=p2',{'a':'p2'}),('a=p4',{'a':'p4'}),('b=p1',{'b':'p1'}),('b=p5',{'b':'p5'}),
                       ('a=p2,b=p1',{'a':'p2','b':'p1'}),('a=p4,b=p5',{'a':'p4','b':'p5'})]:
        try:
            verts,known,unknown=run(ident)
        except Exception as e:
            print(name,'impossible',e); continue
        t=build(verts,known,unknown)
        f=fails(t)
        print(name,'unknown',len(unknown),'leaves',count(t),'fails',len(f))
        for x in f[:3]:
            print('  FAIL', {tuple(sorted(k)):v for k,v in x.items() if v})
        res[name]=(verts,known,t)
    pickle.dump(res,open('trees.pkl','wb'))
