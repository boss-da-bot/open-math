# Generates Lean proofs for the core lemmas (see NOTES). Usage: coregen.py T|A4 MAXV > out
import itertools, sys
sys.setrecursionlimit(100000)
START=sys.argv[1]; MAXV=int(sys.argv[2])
TF = False
NEWEST = False
def key(u,v): return (u,v) if u<v else (v,u)
hc=[0]
def fresh(p):
    hc[0]+=1; return '%s%d'%(p,hc[0])
def V(i): return 'v%d'%i
class St:
    def __init__(s): s.n=0; s.k={}; s.adj={}; s.neq={}; s.mem={}; s.lvl=0
    def copy(s):
        t=St(); t.lvl=s.lvl; t.n=s.n; t.k=dict(s.k); t.adj=dict(s.adj); t.neq=dict(s.neq); t.mem=dict(s.mem); return t
    def setadj(s,u,v,val,term): s.k[key(u,v)]=val; s.adj[key(u,v)]=(u,v,term)
    def adjT(s,u,v):
        assert s.k[key(u,v)]==True
        u0,v0,t=s.adj[key(u,v)]
        return t if (u0,v0)==(u,v) else '(%s).symm'%t
    def nadjT(s,u,v):
        assert s.k[key(u,v)]==False
        u0,v0,t=s.adj[key(u,v)]
        return t if (u0,v0)==(u,v) else '(fun h : G.Adj %s %s => %s h.symm)'%(V(u),V(v),t)
    def neqT(s,u,v):
        if s.k.get(key(u,v))==True: return '(%s).ne'%s.adjT(u,v)
        u0,v0,t=s.neq[key(u,v)]
        return t if (u0,v0)==(u,v) else '(Ne.symm %s)'%t
def nbrs(st,u): return [v for v in range(st.n) if v!=u and st.k.get(key(u,v))==True]
def find_bad(st):
    n=st.n
    A=[0]*n; N=[0]*n
    for (u,v),val in st.k.items():
        if val: A[u]|=1<<v; A[v]|=1<<u
        else: N[u]|=1<<v; N[v]|=1<<u
    for a in range(n):
        m=A[a]
        bs=[b for b in range(n) if m>>b&1]
        for x in range(len(bs)):
            b=bs[x]
            for y in range(x+1,len(bs)):
                c=bs[y]
                com=A[b]&A[c]&~(1<<a)
                if com:
                    d=(com&-com).bit_length()-1
                    return ('C4',(a,b,d,c))
    res=None
    def ext(path,prev):
        # prev: mask of path vertices except the last
        last=path[-1]
        if len(path)==7: return tuple(path)
        cand=A[last]
        while cand:
            lb=cand&-cand; u=lb.bit_length()-1; cand^=lb
            if (prev|(1<<last))>>u&1: continue
            if prev & ~N[u]: continue
            r=ext(path+[u],prev|(1<<last))
            if r: return r
        return None
    for v in range(n):
        r=ext([v],0)
        if r: return ('P7',r)
    return None
def endlen(st):
    n=st.n; k=st.k
    nb=[nbrs(st,u) for u in range(n)]
    best=[1]*n
    def ext(path):
        if len(path)>best[path[-1]]: best[path[-1]]=len(path)
        if len(path)>=7: return
        for u in nb[path[-1]]:
            if u in path: continue
            if all(k.get(key(u,w))==False for w in path[:-1]): ext(path+[u])
    for v in range(n): ext([v])
    return best
def decided(st,w): return all(key(w,v) in st.k for v in range(st.n) if v!=w)
def demand(st,w):
    if not decided(st,w): return None
    KN=nbrs(st,w)
    tri=[(a,b) for a,b in itertools.combinations(KN,2) if st.k.get(key(a,b))==True]
    if len(KN)<=1: return ('h1',KN)
    if len(tri)>=1 and len(KN)<=3: return ('h2',KN,tri[0])
    if len(tri)>=2 and len(KN)<=4: return ('h3',KN,tri[0],tri[1])
    if len(KN)==2:
        for y in KN:
            if decided(st,y) and len(nbrs(st,y))==2: return ('h4',KN,y)
    if len(KN)==4 and len(tri)==1:
        c,d=tri[0]; ab=[z for z in KN if z not in (c,d)]
        a,b=ab
        if decided(st,a) and decided(st,b) and len(nbrs(st,a))==2 and len(nbrs(st,b))==2:
            return ('h5',KN,a,b,c,d)
    return None
out=[]
def emit(ind,line): out.append('  '*ind+line)
def leaf(st,w,ind):
    typ,q=w
    if typ=='C4':
        a,b,c,d=[V(x) for x in q]; A,B,C,D=q
        emit(ind,'exact hC4 ⟨%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s⟩'%(
            a,b,c,d, st.neqT(A,B),st.neqT(A,C),st.neqT(A,D),st.neqT(B,C),st.neqT(B,D),st.neqT(C,D),
            st.adjT(A,B),st.adjT(B,C),st.adjT(C,D),st.adjT(D,A)))
    elif typ=='C3':
        a,b,c=q
        emit(ind,'exact hT %s %s %s'%(st.adjT(a,b),st.adjT(a,c),st.adjT(b,c)))
    elif typ=='P7':
        a=q
        A=[st.adjT(a[i],a[i+1]) for i in range(6)]
        N=[st.nadjT(a[i],a[j]) for i in range(7) for j in range(i+2,7)]
        emit(ind,'exact absurd (hP7 _ (IP_seven %s)) (by simp)'%' '.join(A+N))
nodes=[0]
LEMMAS=[]
SPLIT=int(sys.argv[3]) if len(sys.argv)>3 else 6
GARGS='hC4 hP7 n1 n2 n3 n4 n5'
GPARAMS='(hC4 : C4free G) (hP7 : ∀ L, IP G L → L.length ≤ 6)\n    (n1 : NC1 G S) (n2 : NC2 G S) (n3 : NC3 G S) (n4 : NC4 G S) (n5 : NC5 G S)'
class Fail(Exception): pass
def explore(st,ind):
    nodes[0]+=1
    if nodes[0]%2000==0: print('nodes',nodes[0],'n',st.n,file=sys.stderr,flush=True)
    w=find_bad(st)
    if w: leaf(st,w,ind); return
    if st.n>=st.lvl+SPLIT:
        name=fresh('sub')
        ns=St(); ns.n=st.n; ns.lvl=st.n
        params=[]; args=[]
        for i in range(st.n):
            ns.mem[i]='hm%d'%i; params.append('(hm%d : %s ∈ S)'%(i,V(i))); args.append(st.mem[i])
        for u in range(st.n):
            for v in range(u+1,st.n):
                if (u,v) in st.k:
                    if st.k[(u,v)]:
                        nm='ha%d_%d'%(u,v); params.append('(%s : G.Adj %s %s)'%(nm,V(u),V(v))); args.append(st.adjT(u,v)); ns.setadj(u,v,True,nm)
                    else:
                        nm='hn%d_%d'%(u,v); params.append('(%s : ¬ G.Adj %s %s)'%(nm,V(u),V(v))); args.append(st.nadjT(u,v)); ns.setadj(u,v,False,nm)
                if st.k.get((u,v))!=True:
                    nm='hd%d_%d'%(u,v); params.append('(%s : %s ≠ %s)'%(nm,V(u),V(v))); args.append(st.neqT(u,v)); ns.neq[(u,v)]=(u,v,nm)
        emit(ind,'exact %s %s %s'%(name,GARGS,' '.join(args)))
        save=out[:]; del out[:]
        explore(ns,1)
        body=out[:]; out[:]=save
        hdr='theorem %s %s\n    {%s : α}\n    %s : False := by'%(name,GPARAMS,' '.join(V(i) for i in range(st.n)),' '.join(params))
        LEMMAS.append(hdr+'\n'+'\n'.join(body)+'\n')
        return
    unknown=[(u,v) for u in range(st.n) for v in range(u+1,st.n) if (u,v) not in st.k]
    for p in unknown:
        for val in (True,False):
            s2=st.copy(); s2.k[p]=val; s2.adj[p]=(p[0],p[1],'X')
            w=find_bad(s2)
            if w:
                h=fresh('kk')
                emit(ind,'by_cases %s : G.Adj %s %s'%(h,V(p[0]),V(p[1])))
                sa=st.copy(); sa.setadj(p[0],p[1],True,h)
                sb=st.copy(); sb.setadj(p[0],p[1],False,h)
                if val: leafst=sa; rest=sb
                else: leafst=sb; rest=sa
                emit_branch(None, ind, leafbranch=val, st_leaf=leafst, st_rest=rest)
                return
    cands=[(w,demand(st,w)) for w in range(st.n)]
    cands=[(w,d) for w,d in cands if d]
    lp=endlen(st)
    undec=[w for w in range(st.n) if not decided(st,w)]
    bu=max([lp[w] for w in undec],default=0)
    if cands:
        cands.sort(key=lambda wd:(-lp[wd[0]],wd[0]))
        if bu>lp[cands[0][0]]: cands=[]
    for w,d in cands[:1]:
        if d:
            if st.n>=MAXV:
                print('DEPTH', [(u,v) for (u,v),val in st.k.items() if val], 'demand', w, d[0], file=sys.stderr); raise Fail('depth')
            x=st.n; s2=st.copy(); s2.n+=1
            m=fresh('mm'); ax=fresh('aa')
            KN=d[1]
            if d[0]=='h5':
                a,b,c,dd=d[2],d[3],d[4],d[5]
                p=[z for z in nbrs(st,a) if z!=w][0]; q=[z for z in nbrs(st,b) if z!=w][0]
                ms=[fresh('mm') for _ in range(3)]; axs=[fresh('aa') for _ in range(3)]
                es=[[fresh('ee') for _ in range(4)],[fresh('ee'),fresh('ee')],[fresh('ee'),fresh('ee')]]
                pats=['⟨%s, %s, %s, %s, %s, %s, %s⟩'%(V(x),ms[0],axs[0],*es[0]),
                      '⟨%s, %s, %s, %s, %s⟩'%(V(x),ms[1],axs[1],*es[1]),
                      '⟨%s, %s, %s, %s, %s⟩'%(V(x),ms[2],axs[2],*es[2])]
                emit(ind,'rcases n5 %s %s %s %s %s %s %s %s %s %s %s %s %s %s %s %s %s %s %s %s %s %s with %s'%(
                    V(w),st.mem[w],V(a),st.mem[a],V(b),st.mem[b],V(c),st.mem[c],V(dd),st.mem[dd],
                    st.neqT(c,a),st.neqT(c,b),st.neqT(dd,a),st.neqT(dd,b),
                    st.adjT(w,a),st.adjT(w,b),st.adjT(w,c),st.adjT(w,dd),st.adjT(c,dd),V(p),V(q),'',' | '.join(pats)))
                for i,(ww,E) in enumerate(((w,[a,b,c,dd]),(a,[w,p]),(b,[w,q]))):
                    s2=st.copy(); s2.n+=1
                    s2.mem[x]=ms[i]; s2.setadj(ww,x,True,axs[i])
                    for yy in range(st.n):
                        if yy==ww: continue
                        if yy in E: s2.neq[key(x,yy)]=(x,yy,es[i][E.index(yy)])
                        else: s2.neq[key(x,yy)]=(x,yy,'(fun e => %s (e ▸ %s))'%(st.nadjT(ww,yy),axs[i]))
                    emit(ind,'·'); i0=len(out)-1
                    explore(s2,ind+1); merge(i0)
                return
            if d[0]=='h4':
                y=d[2]; p=[z for z in KN if z!=y][0]; q=[z for z in nbrs(st,y) if z!=w][0]
                m=fresh('mm'); ax=fresh('aa'); e1=fresh('ee'); e2=fresh('ee')
                emit(ind,'rcases n4 %s %s %s %s %s %s %s with ⟨%s, %s, %s, %s, %s⟩ | ⟨%s, %s, %s, %s, %s⟩'%(
                    V(w),st.mem[w],V(y),st.mem[y],st.adjT(w,y),V(p),V(q),V(x),m,ax,e1,e2,V(x),m,ax,e1,e2))
                for (ww,E) in ((w,[y,p]),(y,[w,q])):
                    s2=st.copy(); s2.n+=1
                    s2.mem[x]=m; s2.setadj(ww,x,True,ax)
                    for yy in range(st.n):
                        if yy==ww: continue
                        if yy in E: s2.neq[key(x,yy)]=(x,yy,[e1,e2][E.index(yy)])
                        else: s2.neq[key(x,yy)]=(x,yy,'(fun e => %s (e ▸ %s))'%(st.nadjT(ww,yy),ax))
                    emit(ind,'·'); i0=len(out)-1
                    explore(s2,ind+1); merge(i0)
                return
            if d[0]=='h1':
                E=[KN[0]]
                es=[fresh('ee')]
                emit(ind,'obtain ⟨%s, %s, %s, %s⟩ := n1 %s %s %s'%(V(x),m,ax,es[0],V(w),st.mem[w],V(E[0])))
            elif d[0]=='h2':
                a,b=d[2]; others=[c for c in KN if c not in (a,b)]; c=others[0] if others else a
                E=[a,b,c]; es=[fresh('ee') for _ in E]
                emit(ind,'obtain ⟨%s, %s, %s, %s, %s, %s⟩ := n2 %s %s %s %s %s %s %s %s %s %s'%(V(x),m,ax,es[0],es[1],es[2],
                    V(w),st.mem[w],V(a),st.mem[a],V(b),st.mem[b],V(c),st.adjT(w,a),st.adjT(w,b),st.adjT(a,b)))
            else:
                a,b=d[2]; c,dd=d[3]
                E=[a,b,c,dd]; es=[fresh('ee') for _ in E]
                emit(ind,'obtain ⟨%s, %s, %s, %s, %s, %s, %s⟩ := n3 %s %s %s %s %s %s %s %s %s %s %s %s %s %s %s %s'%(V(x),m,ax,es[0],es[1],es[2],es[3],
                    V(w),st.mem[w],V(a),st.mem[a],V(b),st.mem[b],V(c),st.mem[c],V(dd),st.mem[dd],
                    st.adjT(w,a),st.adjT(w,b),st.adjT(a,b),st.adjT(w,c),st.adjT(w,dd),st.adjT(c,dd)))
            assert set(KN)<=set(E)
            s2.mem[x]=m; s2.setadj(w,x,True,ax)
            for y in range(st.n):
                if y==w: continue
                if y in E: s2.neq[key(x,y)]=(x,y,es[E.index(y)])
                else:
                    s2.neq[key(x,y)]=(x,y,'(fun e => %s (e ▸ %s))'%(st.nadjT(w,y),ax))
            explore(s2,ind); return
    if not unknown: raise Fail('fail')
    def unk(w): return sum(1 for v in range(st.n) if v!=w and key(w,v) not in st.k)
    w=min((w for w in range(st.n) if unk(w)>0), key=lambda w:(-lp[w],unk(w)))
    p=next(q for q in unknown if w in q)
    h=fresh('kk')
    emit(ind,'by_cases %s : G.Adj %s %s'%(h,V(p[0]),V(p[1])))
    sa=st.copy(); sa.setadj(p[0],p[1],True,h)
    sb=st.copy(); sb.setadj(p[0],p[1],False,h)
    emit(ind,'·'); i0=len(out)-1
    explore(sa,ind+1); merge(i0)
    emit(ind,'·'); i1=len(out)-1
    explore(sb,ind+1); merge(i1)
def merge(i):
    # put first line of block after the bullet
    nxt=out[i+1].lstrip()
    out[i]=out[i]+' '+nxt; del out[i+1]
def emit_branch(_, ind, leafbranch, st_leaf, st_rest):
    # by_cases already emitted; positive branch first
    if leafbranch:  # positive is leaf
        emit(ind,'·'); i0=len(out)-1; leaf(st_leaf,find_bad(st_leaf),ind+1); merge(i0)
        emit(ind,'·'); i1=len(out)-1; explore(st_rest,ind+1); merge(i1)
    else:
        emit(ind,'·'); i0=len(out)-1; explore(st_rest,ind+1); merge(i0)
        emit(ind,'·'); i1=len(out)-1; leaf(st_leaf,find_bad(st_leaf),ind+1); merge(i1)
st=St()
if START=='T':
    st.n=3
    for i in range(3): st.mem[i]='m%d'%i
    st.setadj(0,1,True,'a01'); st.setadj(0,2,True,'a02'); st.setadj(1,2,True,'a12')
    header='theorem core_tri (hC4 : C4free G) (hP6 : ∀ L, IP G L → L.length ≤ 5) (n1 : NC1 G S) (n2 : NC2 G S)\n    (n3 : NC3 G S) {v0 v1 v2 : α} (m0 : v0 ∈ S) (m1 : v1 ∈ S) (m2 : v2 ∈ S)\n    (a01 : G.Adj v0 v1) (a02 : G.Adj v0 v2) (a12 : G.Adj v1 v2) : False := by'
else:
    st.n=5
    for i in range(5): st.mem[i]='m%d'%i
    for i in range(1,5): st.setadj(0,i,True,'a0%d'%i)
    for i,j in itertools.combinations(range(1,5),2):
        st.setadj(i,j,False,'n%d%d'%(i,j)); st.neq[(i,j)]=(i,j,'d%d%d'%(i,j))
    header=('theorem core7t_A4 (hC4 : C4free G) (hP7 : ∀ L, IP G L → L.length ≤ 6)\n'
      '    (n1 : NC1 G S) (n2 : NC2 G S) (n3 : NC3 G S) (n4 : NC4 G S) (n5 : NC5 G S)\n'
      '    {v0 v1 v2 v3 v4 : α} (m0 : v0 ∈ S) (m1 : v1 ∈ S) (m2 : v2 ∈ S) (m3 : v3 ∈ S) (m4 : v4 ∈ S)\n'
      '    (a01 : G.Adj v0 v1) (a02 : G.Adj v0 v2) (a03 : G.Adj v0 v3) (a04 : G.Adj v0 v4)\n'
      '    (n12 : ¬ G.Adj v1 v2) (n13 : ¬ G.Adj v1 v3) (n14 : ¬ G.Adj v1 v4) (n23 : ¬ G.Adj v2 v3)\n'
      '    (n24 : ¬ G.Adj v2 v4) (n34 : ¬ G.Adj v3 v4) (d12 : v1 ≠ v2) (d13 : v1 ≠ v3) (d14 : v1 ≠ v4)\n'
      '    (d23 : v2 ≠ v3) (d24 : v2 ≠ v4) (d34 : v3 ≠ v4) : False := by')
explore(st,1)
for L in LEMMAS: print(L)
print(header)
print('\n'.join(out))
print('nodes',nodes[0],file=sys.stderr)
