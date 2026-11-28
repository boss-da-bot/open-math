import os, sys
os.environ.setdefault('NO_H3','1'); os.environ.setdefault('NO_H4','1')
import gameK as g
INF=10**12
memo={}
def kids(s,mv):
    if mv[0]=='par':
        _,x,i=mv; return [g.add(s,S,L) for S in g.nbr_sets(s,1<<x) for L in g.label_options(s,S,{i:s.lab[x][i]-1})]
    if mv[0]=='deg':
        return [g.add(s,S,L) for S in g.nbr_sets(s,1<<mv[1]) for L in g.label_options(s,S,{})]
    return None
def size(s,d):
    if g.has_ip(s.adj): return 1
    if d==0: return INF
    k=(g.key(s),d)
    if k in memo: return memo[k]
    best=INF
    for mv in set(g.moves(s)):
        ch=kids(s,mv)
        if ch is None: continue
        tot=0
        for c in ch:
            tot+=size(c,d-1)
            if tot>=best: break
        if tot<best: best=tot
    memo[k]=best
    return best
if __name__=='__main__':
    D=int(sys.argv[1]) if len(sys.argv)>1 else 4
    tot=0
    for s in g.initial_states():
        x=size(s,D); tot+=x; print(x,flush=True)
    print('total leaves',tot)
