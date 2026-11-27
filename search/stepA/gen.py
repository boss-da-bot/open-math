import itertools
def consistent(k, dist):
    for c,D in dist.items():
        for key,val in k.items():
            if val:
                u,v=tuple(key)
                if u in D and v in D and abs(D[u]-D[v])>=2: return False
    return True
def adj(k,u,v): return k.get(frozenset((u,v)))
def find_w(verts,k,order=None):
    for q in itertools.combinations(verts,4):
        for a,b,c,d in [(q[0],q[1],q[2],q[3]),(q[0],q[1],q[3],q[2]),(q[0],q[2],q[1],q[3])]:
            if all(adj(k,x,y)==True for x,y in [(a,b),(b,c),(c,d),(d,a)]):
                return ('C4',(a,b,c,d))
    nb={v:[u for u in verts if adj(k,u,v)==True] for v in verts}
    best=[None]
    def ext(path):
        if best[0]: return
        if len(path)==6:
            best[0]=('P6',tuple(path)); return
        last=path[-1]
        for u in nb[last]:
            if u in path: continue
            if all(adj(k,u,w)==False for w in path[:-1]): ext(path+[u])
    for v in verts:
        ext([v])
        if best[0]: return best[0]
    def extc(path):
        if best[0]: return
        if len(path)==6:
            if adj(k,path[-1],path[0])==True: best[0]=('C6',tuple(path))
            return
        last=path[-1]
        for u in nb[last]:
            if u in path: continue
            ok=True
            for i,w in enumerate(path[:-1]):
                if i==0 and len(path)==5: continue
                if adj(k,u,w)!=False: ok=False;break
            if ok: extc(path+[u])
    for v in verts:
        extc([v])
        if best[0]: return best[0]
    return None
def build(verts,k,unknown,dist,stats):
    w=find_w(verts,k)
    if w: return ('leaf',w)
    if not unknown:
        stats.append(dict(k)); return ('FAIL',)
    best=None
    for u in unknown:
        sc=0
        for val in (True,False):
            k2=dict(k);k2[u]=val
            if consistent(k2,dist) and not find_w(verts,k2): sc+=1
        if best is None or sc<best[0]: best=(sc,u)
        if sc==0: break
    u=best[1]; rest=[x for x in unknown if x!=u]
    out=['split',tuple(sorted(u))]
    for val in (True,False):
        k2=dict(k);k2[u]=val
        if not consistent(k2,dist): out.append(('dist',))
        else: out.append(build(verts,k2,rest,dist,stats))
    return tuple(out)
def count(t):
    if t[0]!='split': return 1
    return count(t[2])+count(t[3])
