# Reveal game: prove "C4-free, min degree >= DEG, dist(q0,q_DIST) >= DIST  =>  induced P_TARGET".
# State = revealed graph (all pairs decided). Prover picks v with revealed degree < DEG; adversary adds new
# vertex w adjacent to v and to any set S of revealed vertices keeping C4-free (and triangle-free if TF) and
# revealed dist(q0,q_DIST) >= DIST. Prover wins when revealed graph has induced path on TARGET vertices.
# Sound: any real graph G gives an adversary strategy (reveal a true outside neighbour), revealed graph is an
# induced subgraph of G, revealed distances >= true distances.
import sys
DEG=int(sys.argv[1]); DIST=int(sys.argv[2]); TARGET=int(sys.argv[3]); MAXD=int(sys.argv[4]); TF=int(sys.argv[5]) if len(sys.argv)>5 else 0
import os
ENDTF=int(os.environ.get('ENDTF','0'))
def has_ip(adj,k,t):
    def ext(last,length,blocked):
        if length>=t: return True
        m=adj[last]&~blocked; nb=blocked|adj[last]
        while m:
            w=(m&-m).bit_length()-1; m&=m-1
            if ext(w,length+1,nb|(1<<w)): return True
        return False
    return any(ext(s,1,1<<s) for s in range(k))
def dist(adj,a,b):
    seen=1<<a; fr=seen; d=0
    while fr:
        if fr>>b&1: return d
        nf=0; m=fr
        while m:
            x=(m&-m).bit_length()-1; m&=m-1; nf|=adj[x]
        nf&=~seen; seen|=nf; fr=nf; d+=1
    return 99
nodes=0
def lip_end(adj,x):
    best=[0]
    def ext(last,length,blocked):
        if length>best[0]: best[0]=length
        m=adj[last]&~blocked; nb=blocked|adj[last]
        while m:
            w=(m&-m).bit_length()-1; m&=m-1; ext(w,length+1,nb|(1<<w))
    ext(x,1,1<<x); return best[0]
def win(adj,depth):
    global nodes; nodes+=1
    if has_ip(adj,len(adj),TARGET): return True
    if depth==0: return False
    sc=[lip_end(adj,v) for v in range(len(adj))]
    for v in sorted(range(len(adj)),key=lambda v:-sc[v]):
        if bin(adj[v]).count('1')<DEG and all_ok(adj,v,depth): return True
    return False
def options(adj,v):
    k=len(adj)
    others=[u for u in range(k) if u!=v and not (adj[u]&adj[v]) and not (TF and adj[u]>>v&1)]
    res=[]
    def rec(i,S,Sm):
        if i==len(others): res.append(Sm); return
        rec(i+1,S,Sm)
        u=others[i]
        if all(not(adj[u]&adj[s]) and not(TF and adj[u]>>s&1) for s in S): rec(i+1,S+[u],Sm|(1<<u))
    rec(0,[v],1<<v)
    if ENDTF:
        E=(1<<0)|((1<<DIST) if ENDTF==1 else 0)
        def ok(Sm):
            # triangle w,a,b with a,b in S adjacent and (a or b in E): forbidden
            m=Sm
            while m:
                a=(m&-m).bit_length()-1; m&=m-1
                if (adj[a]&Sm) and ((1<<a)&E or adj[a]&Sm&E): return False
            return True
        if ENDTF==3:   # forbid only the triangle q0 q1 *
            ok=lambda S: not (S>>0&1 and S>>1&1)
        if ENDTF==4:   # forbid triangles q0 x y with x,y != q1
            def ok(S):
                if not S>>0&1:
                    # w not adjacent to q0: triangle q0,w,? impossible
                    return True
                m=S&adj[0]&~(1<<1)
                return m==0
        res=[S for S in res if ok(S)]
    return res
def all_ok(adj,v,depth):
    k=len(adj)
    for Sm in options(adj,v):
        nadj=list(adj)+[Sm]
        for u in range(k):
            if Sm>>u&1: nadj[u]|=1<<k
        if dist(nadj,0,DIST)<DIST: continue
        if not win(nadj,depth-1): return False
    return True
if __name__=="__main__":
    adj=[0]*(DIST+1)
    for i in range(DIST): adj[i]|=1<<(i+1); adj[i+1]|=1<<i
    for d in range(int(sys.argv[6]) if len(sys.argv)>6 else 1,MAXD+1):
        r=win(adj,d); print("depth",d,"win" if r else "no",nodes,flush=True)
        if r: break
