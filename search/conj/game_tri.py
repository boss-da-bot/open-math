# Unlabelled reveal game with extra hypothesis ALLTRI: every vertex lies in a triangle.
# Claim: C4-free, min degree >= DEG, every vertex in a triangle, dist(q0,qDIST) >= DIST => induced P_TARGET.
import sys
from game_ord import has_ip, dist, lip_end
DEG,DIST,TARGET,MAXD=map(int,sys.argv[1:5]); MIND=int(sys.argv[5]) if len(sys.argv)>5 else 1
nodes=0
def opts(adj,must):
    # all S (bitmask) containing 'must' (bitmask) such that pairs in S share no revealed neighbour
    k=len(adj); M=[u for u in range(k) if must>>u&1]
    for i in range(len(M)):
        for j in range(i+1,len(M)):
            if adj[M[i]]&adj[M[j]]: return []
    others=[u for u in range(k) if not must>>u&1 and all(not(adj[u]&adj[s]) for s in M)]
    res=[]
    def rec(i,S):
        if i==len(others): res.append(S); return
        rec(i+1,S); u=others[i]
        m=S; ok=True
        while m:
            s=(m&-m).bit_length()-1; m&=m-1
            if adj[u]&adj[s]: ok=False;break
        if ok: rec(i+1,S|(1<<u))
    rec(0,must); return res
def add(adj,S):
    k=len(adj); n=list(adj)+[S]
    for u in range(k):
        if S>>u&1: n[u]|=1<<k
    return n
def okdist(adj): return dist(adj,0,DIST)>=DIST
def intri(adj,x):
    m=adj[x]
    while m:
        y=(m&-m).bit_length()-1; m&=m-1
        if adj[x]&adj[y]: return True
    return False
def win(adj,depth):
    global nodes; nodes+=1
    if has_ip(adj,len(adj),TARGET): return True
    if depth==0: return False
    k=len(adj); sc=[lip_end(adj,v) for v in range(k)]
    for x in sorted(range(k),key=lambda v:-sc[v]):
        if not intri(adj,x):
            if tri_move(adj,x,depth): return True
        if bin(adj[x]).count('1')<DEG:
            if all(not okdist(n:=add(adj,S)) or win(n,depth-1) for S in opts(adj,1<<x)): return True
    return False
def tri_move(adj,x,depth):
    # (a) triangle x,y,z with y revealed neighbour, z new
    m=adj[x]
    while m:
        y=(m&-m).bit_length()-1; m&=m-1
        for S in opts(adj,(1<<x)|(1<<y)):
            n=add(adj,S)
            if okdist(n) and not win(n,depth-1): return False
    # (b) both new: w then z; costs 2 depth? count as one level each
    if depth<2: return False
    for S in opts(adj,1<<x):
        n=add(adj,S)
        if not okdist(n): continue
        w=len(adj)
        for S2 in opts(n,(1<<x)|(1<<w)):
            n2=add(n,S2)
            if okdist(n2) and not win(n2,depth-2): return False
    return True
if __name__=="__main__":
    adj=[0]*(DIST+1)
    for i in range(DIST): adj[i]|=1<<(i+1); adj[i+1]|=1<<i
    for d in range(MIND,MAXD+1):
        r=win(adj,d); print("depth",d,"win" if r else "no",nodes,flush=True)
        if r: break
