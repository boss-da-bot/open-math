import itertools, sys
from gen import find_w
sys.setrecursionlimit(100000)
cnt=[0]
def fresh(p='h'):
    cnt[0]+=1; return '%s%d'%(p,cnt[0])
class St:
    def __init__(s):
        s.verts=[]; s.adj={}; s.neq={}; s.dist={}  # adj: frozenset->(u,v,val,term); dist: c->{v:(d,term)}
    def copy(s):
        t=St(); t.verts=list(s.verts); t.adj=dict(s.adj); t.neq=dict(s.neq)
        t.dist={c:dict(D) for c,D in s.dist.items()}; return t
    def k(s): return {key:val[2] for key,val in s.adj.items()}
    def known(s,u,v):
        x=s.adj.get(frozenset((u,v))); return None if x is None else x[2]
    def adjT(s,u,v):
        u0,v0,val,t=s.adj[frozenset((u,v))]
        assert val
        return t if (u0,v0)==(u,v) else '(%s).symm'%t
    def nadjT(s,u,v):
        u0,v0,val,t=s.adj[frozenset((u,v))]
        assert not val
        return t if (u0,v0)==(u,v) else '(fun h => %s h.symm)'%t
    def dT(s,c,v): return s.dist[c][v][1]
    def neqT(s,u,v):
        if s.known(u,v): return '(%s).ne'%s.adjT(u,v)
        key=frozenset((u,v))
        if key in s.neq:
            u0,v0,t=s.neq[key]
            return t if (u0,v0)==(u,v) else '(Ne.symm %s)'%t
        for c,D in s.dist.items():
            if u in D and v in D and D[u][0]!=D[v][0]:
                return '(ne_of_dist %s %s (by norm_num))'%(D[u][1],D[v][1])
        raise Exception('no neq %s %s'%(u,v))
    def setadj(s,u,v,val,t): s.adj[frozenset((u,v))]=(u,v,val,t)
    def distconflict(s,u,v):
        # adjacency u~v contradicts a distance dict?
        for c,D in s.dist.items():
            if u in D and v in D and abs(D[u][0]-D[v][0])>=2:
                return '(nadj_of_dist hG %s %s (by norm_num))'%(D[u][1],D[v][1])
        return None
out=[]
def emit(ind,line): out.append('  '*ind+line)
def leaf(st,w,ind):
    typ,q=w
    if typ=='C4':
        a,b,c,d=q
        emit(ind,'exact (hC4 ⟨%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s⟩).elim'%(
            a,b,c,d, st.neqT(a,b),st.neqT(a,c),st.neqT(a,d),st.neqT(b,c),st.neqT(b,d),st.neqT(c,d),
            st.adjT(a,b),st.adjT(b,c),st.adjT(c,d),st.adjT(d,a)))
    elif typ=='P6':
        a=q
        A=[st.adjT(a[i],a[i+1]) for i in range(5)]
        N=[st.nadjT(a[i],a[j]) for i,j in [(0,2),(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)]]
        emit(ind,'exact absurd (hP6 _ (IP_six %s)) (by simp)'%' '.join(A+N))
    elif typ=='C6':
        c=q
        A=[st.adjT(c[i],c[(i+1)%6]) for i in range(6)]
        N=[st.nadjT(c[i],c[j]) for i,j in [(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)]]
        emit(ind,'exact ⟨%s, ⟨%s⟩⟩'%(', '.join(c),', '.join(A+N)))
def truedist(st,c):
    D={c:(0,'(dist_self_eq %s)'%c)}
    for v in st.verts:
        if v!=c and st.known(c,v): D[v]=(1,'(dist_eq_one_iff_adj.mpr %s)'%st.adjT(c,v))
    for v in st.verts:
        if v in D: continue
        for w in st.verts:
            if st.known(c,w) and st.known(w,v):
                D[v]=(2,'(dist_two hG %s %s %s %s)'%(st.neqT(c,v),st.nadjT(c,v),st.adjT(c,w),st.adjT(w,v)))
                break
    return D
def explore(st,ind,rnd,newid):
    w=find_w(st.verts,st.k())
    if w: leaf(st,w,ind); return
    unknown=[frozenset(c) for c in itertools.combinations(st.verts,2) if frozenset(c) not in st.adj]
    if unknown:
        # choose split like multi.py (consistency = no dist conflict)
        best=None
        for u in unknown:
            sc=0
            for val in (True,False):
                kk=st.k(); kk[u]=val
                a,b=tuple(u)
                if val and st.distconflict(a,b): continue
                if not find_w(st.verts,kk): sc+=1
            if best is None or sc<best[0]: best=(sc,u)
            if sc==0: break
        a,b=sorted(best[1],key=st.verts.index)
        h=fresh('k')
        emit(ind,'by_cases %s : G.Adj %s %s'%(h,a,b))
        # pos
        emit(ind,'·'); 
        dc=st.distconflict(a,b)
        if dc: emit(ind+1,'exact absurd %s %s'%(h,dc))
        else:
            s1=st.copy(); s1.setadj(a,b,True,h); explore(s1,ind+1,rnd,newid)
        emit(ind,'·')
        s0=st.copy(); s0.setadj(a,b,False,h); explore(s0,ind+1,rnd,newid)
        return
    if rnd>=3: raise Exception('FAIL depth')
    cands=[c for c in st.verts if len(truedist(st,c))==len(st.verts)]
    c=cands[0]
    D=truedist(st,c)
    st=st.copy(); st.dist[c]=dict(D)
    N1=[v for v in st.verts if D[v][0]==1]; N2=[v for v in st.verts if D[v][0]==2]
    A='A%d'%newid; B='B%d'%newid; z='z%d'%newid
    hcA,hAB,hBz,dA,dB,dz=[fresh('g') for _ in range(6)]
    emit(ind,'obtain ⟨%s, %s, %s, %s, %s, %s, %s, %s, %s⟩ := geo %s'%(A,B,z,hcA,hAB,hBz,dA,dB,dz,c))
    identA(st,ind,rnd,newid,c,A,B,z,hcA,hAB,hBz,dA,dB,dz,N1,N2,[])
def identA(st,ind,rnd,newid,c,A,B,z,hcA,hAB,hBz,dA,dB,dz,N1,N2,negs):
    # try A = N1[i] sequentially
    if N1:
        v=N1[0]; e=fresh('e')
        emit(ind,'by_cases %s : %s = %s'%(e,A,v))
        emit(ind,'·')
        # A := v ; fact Adj v B
        tAB=fresh('f')
        emit(ind+1,'have %s : G.Adj %s %s := by rw [← %s]; exact %s'%(tAB,v,B,e,hAB))
        identB(st.copy(),ind+1,rnd,newid,c,v,B,z,tAB,hBz,dB,dz,N2,[],Anew=False)
        emit(ind,'·')
        identA(st,ind+1,rnd,newid,c,A,B,z,hcA,hAB,hBz,dA,dB,dz,N1[1:],N2,negs+[(v,e)])
        return
    # A new
    st=st.copy(); st.verts.append(A)
    st.setadj(c,A,True,hcA)
    st.dist[c][A]=(1,dA)
    for v,e in negs: st.neq[frozenset((A,v))]=(A,v,e)
    identB(st,ind,rnd,newid,c,A,B,z,hAB,hBz,dB,dz,N2,[],Anew=True)
def identB(st,ind,rnd,newid,c,Ap,B,z,tAB,hBz,dB,dz,N2,negs,Anew):
    if N2:
        u=N2[0]; e=fresh('e')
        emit(ind,'by_cases %s : %s = %s'%(e,B,u))
        emit(ind,'·')
        tAu=fresh('f'); tuz=fresh('f')
        emit(ind+1,'have %s : G.Adj %s %s := by rw [← %s]; exact %s'%(tAu,Ap,u,e,tAB))
        emit(ind+1,'have %s : G.Adj %s %s := by rw [← %s]; exact %s'%(tuz,u,z,e,hBz))
        s1=st.copy()
        kv=s1.known(Ap,u) if frozenset((Ap,u)) in s1.adj else None
        if kv is False:
            emit(ind+1,'exact absurd %s %s'%(tAu,s1.nadjT(Ap,u)))
        else:
            dc=s1.distconflict(Ap,u)
            if dc and kv is None:
                emit(ind+1,'exact absurd %s %s'%(tAu,dc))
            else:
                if kv is None: s1.setadj(Ap,u,True,tAu)
                finish(s1,ind+1,rnd,newid,c,u,z,tuz,dz)
        emit(ind,'·')
        identB(st,ind+1,rnd,newid,c,Ap,B,z,tAB,hBz,dB,dz,N2[1:],negs+[(u,e)],Anew)
        return
    st=st.copy(); st.verts.append(B)
    st.setadj(Ap,B,True,tAB)
    st.dist[c][B]=(2,dB)
    for u,e in negs: st.neq[frozenset((B,u))]=(B,u,e)
    finish(st,ind,rnd,newid,c,B,z,hBz,dz)
def finish(st,ind,rnd,newid,c,Bp,z,tBz,dz):
    st=st.copy()
    st.verts.append(z)
    st.dist[c][z]=(3,dz)
    st.setadj(Bp,z,True,tBz)
    # B not adj c
    if frozenset((Bp,c)) not in st.adj:
        st.setadj(c,Bp,False,'(nadj_of_dist hG %s %s (by norm_num))'%(st.dT(c,c),st.dT(c,Bp)))
    for u in st.verts:
        if u!=z and st.dist[c].get(u,(9,))[0]<=1 and frozenset((u,z)) not in st.adj:
            st.setadj(u,z,False,'(nadj_of_dist hG %s %s (by norm_num))'%(st.dT(c,u),st.dT(c,z)))
    explore(st,ind,rnd+1,newid+1)
# initial state
st=St()
P=['p1','p2','p3','p4','p5']
st.verts=list(P)
names={(0,1):'h12',(1,2):'h23',(2,3):'h34',(3,4):'h45',(0,2):'n13',(0,3):'n14',(0,4):'n15',(1,3):'n24',(1,4):'n25',(2,4):'n35'}
for (i,j),nm in names.items():
    st.setadj(P[i],P[j], j==i+1, nm)
for i in range(5):
    for j in range(i+1,5):
        if j>i+1: st.neq[frozenset((P[i],P[j]))]=(P[i],P[j],'q%d%d'%(i+1,j+1))
explore(st,1,0,0)
hdr='''import OpenMath.P6Free

/-! Generated by `search/stepA/genlean.py`: the case analysis of Step A. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace OpenMath.P6Free

open SimpleGraph OpenMath.Chung OpenMath.P5Free

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

/-- Step A: in a connected `C4`-free graph without an induced `P6`, in which every vertex has a
vertex at distance `3`, an induced `P5` forces an induced `C6`. -/
theorem stepA_core (hG : G.Connected) (hC4 : C4free G) (hP6 : ∀ L, IP G L → L.length ≤ 5)
    (geo : ∀ c : α, ∃ A B z : α, G.Adj c A ∧ G.Adj A B ∧ G.Adj B z ∧ G.dist c A = 1 ∧
      G.dist c B = 2 ∧ G.dist c z = 3)
    (p1 p2 p3 p4 p5 : α) (h12 : G.Adj p1 p2) (h23 : G.Adj p2 p3) (h34 : G.Adj p3 p4)
    (h45 : G.Adj p4 p5) (n13 : ¬ G.Adj p1 p3) (n14 : ¬ G.Adj p1 p4) (n15 : ¬ G.Adj p1 p5)
    (n24 : ¬ G.Adj p2 p4) (n25 : ¬ G.Adj p2 p5) (n35 : ¬ G.Adj p3 p5)
    (q13 : p1 ≠ p3) (q14 : p1 ≠ p4) (q15 : p1 ≠ p5) (q24 : p2 ≠ p4) (q25 : p2 ≠ p5)
    (q35 : p3 ≠ p5) :
    ∃ c0 c1 c2 c3 c4 c5 : α, IC6 G c0 c1 c2 c3 c4 c5 := by
'''
open(sys.argv[1],'w').write(hdr+'\n'.join(out)+'\n\nend OpenMath.P6Free\n')
print('lines',len(out))
