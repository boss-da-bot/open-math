import itertools, pickle
from gen import *
base=['p1','p2','p3','p4','p5','b','y']
def basek(b_p1):
    k={}
    P=['p1','p2','p3','p4','p5']
    for i in range(5):
        for j in range(i+1,5): k[frozenset((P[i],P[j]))]=(j==i+1)
    for u,v,val in [('b','p2',1),('b','p5',1),('b','y',1),('b','p3',0),('b','p4',0),('b','p1',b_p1),
                    ('y','p1',0),('y','p2',0),('y','p3',0),('y','p4',0),('y','p5',0)]:
        k[frozenset((u,v))]=bool(val)
    return k
allres={}
for b_p1 in (1,0):
    k0=basek(b_p1)
    dB={'b':0,'p2':1,'p5':1,'y':1,'p3':2,'p4':2,'p1':1 if b_p1 else 2}
    dP3={'p3':0,'p2':1,'p4':1,'p1':2,'p5':2,'b':2,'y':3}
    N1=[v for v in base if dB.get(v)==1]; N2=[v for v in base if dB.get(v)==2]
    for A in N1+['A']:
        for B in N2+['B']:
            verts=list(base)
            if A=='A': verts.append('A')
            if B=='B': verts.append('B')
            verts.append('z')
            k=dict(k0)
            D=dict(dB); D.update({A:1,B:2,'z':3})
            def setk(u,v,val):
                if u==v: return val==False
                key=frozenset((u,v))
                if key in k and k[key]!=val: return False
                k[key]=val; return True
            ok=setk(A,'b',True) and setk(B,A,True) and setk('z',B,True) and setk(B,'b',False)
            for u in verts:
                if u!='z' and D.get(u,9)<=1: ok=ok and setk('z',u,False)
            if not ok: print(b_p1,A,B,'impossible'); continue
            dist={'b':D,'p3':dP3}
            if not consistent(k,dist): print(b_p1,A,B,'dist-impossible'); continue
            unknown=[frozenset(c) for c in itertools.combinations(verts,2) if frozenset(c) not in k]
            stats=[]
            t=build(verts,k,unknown,dist,stats)
            print(b_p1,A,B,'unknown',len(unknown),'leaves',count(t),'fails',len(stats),flush=True)
            for s in stats[:2]: print('   FAIL',sorted(tuple(sorted(x)) for x,v in s.items() if v))
            allres[(b_p1,A,B)]=(verts,k,dist,t)
pickle.dump(allres,open('round2.pkl','wb'))
