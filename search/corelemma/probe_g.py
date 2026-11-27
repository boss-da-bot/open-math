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
    def __init__(s): s.n=0; s.k={}; s.adj={}; s.neq={}; s.mem={}
    def copy(s):
        t=St(); t.n=s.n; t.k=dict(s.k); t.adj=dict(s.adj); t.neq=dict(s.neq); t.mem=dict(s.mem); return t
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
        if len(path)==7: res[0]=('P7',tuple(path)); return
        for u in nb[path[-1]]:
            if u in path: continue
            if all(k.get(key(u,w))==False for w in path[:-1]): ext(path+[u])
    for v in range(n):
        ext([v])
        if res[0]: return res[0]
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
    T=lambda v: dt(st,v)
    me=T(w)
    if me==(2,0):
        y1,y2=KN
        for y,o in ((y1,y2),(y2,y1)):
            if T(y)==(5,2): return ('g',[(w,KN),(y,nbrs(st,y))])
        if T(y1) and T(y2):
            ts={T(y1),T(y2)}
            if (5,2) in ts and (ts&{(4,1),(7,3)} or T(y1)==T(y2)==(5,2)):
                return ('g',[(w,KN),(y1,nbrs(st,y1)),(y2,nbrs(st,y2))])
    if me==(5,2):
        trv=set(x for p in tri for x in p); other=[z for z in KN if z not in trv]
        if len(other)==1 and T(other[0])==(5,2):
            y=other[0]
            if w not in set(x for p in tritab(st,y) for x in p):
                return ('g',[(w,KN),(y,nbrs(st,y))])
    if me==(4,1):
        c,d=tri[0]; ab=[z for z in KN if z not in (c,d)]
        for a,b in (ab,ab[::-1]):
            if T(a)==(2,0) and T(b)==(5,2):
                return ('g',[(w,KN),(a,nbrs(st,a)),(b,nbrs(st,b))])
    return None
def tritab(st,v):
    KN=nbrs(st,v); return [(a,b) for a,b in itertools.combinations(KN,2) if st.k.get(key(a,b))==True]
def dt(st,v):
    if not decided(st,v): return None
    return (len(nbrs(st,v)),len(tritab(st,v)))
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
class Fail(Exception): pass
import random
W=[1.0]; EST=[0.0]
def explore(st,ind):
    nodes[0]+=1; EST[0]+=W[0]
    w=find_bad(st)
    if w: leaf(st,w,ind); return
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
                0 and print('DEPTH', [(u,v) for (u,v),val in st.k.items() if val], 'demand', w, d[0], file=sys.stderr); raise Fail('depth')
            x=st.n; s2=st.copy(); s2.n+=1
            m=fresh('mm'); ax=fresh('aa')
            KN=d[1]
            if d[0]=='g':
                emit(ind,'sorry -- gen rule')
                ch=random.choice(d[1]); W[0]*=len(d[1])
                for (ww,E) in [ch]:
                    s2=st.copy(); s2.n+=1
                    s2.mem[x]='m'; s2.setadj(ww,x,True,'ax')
                    for yy in range(st.n):
                        if yy==ww: continue
                        s2.neq[key(x,yy)]=(x,yy,'e')
                    explore(s2,ind+1)
                return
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
                L5=list(enumerate(((w,[a,b,c,dd]),(a,[w,p]),(b,[w,q])))); W[0]*=3
                for i,(ww,E) in [random.choice(L5)]:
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
                L4=[(w,[y,p]),(y,[w,q])]; W[0]*=2
                for (ww,E) in [random.choice(L4)]:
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
    W[0]*=2
    explore(random.choice([sa,sb]),ind+1)
def merge(i):
    # put first line of block after the bullet
    nxt=out[i+1].lstrip()
    out[i]=out[i]+' '+nxt; del out[i+1]
def emit_branch(_, ind, leafbranch, st_leaf, st_rest):
    # by_cases already emitted; positive branch first
    EST[0]+=W[0]; explore(st_rest,ind+1); return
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
import copy
res=[]
for it in range(int(sys.argv[3])):
    W[0]=1.0; EST[0]=0.0; out.clear()
    try:
        explore(copy.deepcopy(st),1); res.append(EST[0])
    except Fail: res.append(-1)
print('probes',len(res),'fails',res.count(-1),'mean',sum(r for r in res if r>0)/max(1,len([r for r in res if r>0])),'max',max(res),file=sys.stderr)
sys.exit(0)
print(header)
print('\n'.join(out))
print('nodes',nodes[0],file=sys.stderr)
