"""Brute-force test of Lemma B / Corollary B' (proof.md) on random small girth>=5 graphs.
For each graph G: Lmax = most vertices of an induced path; k = Lmax - 1 (so G has no induced P_{k+2}).
For every root h and every induced path P from h on exactly k vertices, check:
 (a) every child y of a free z touches P n (N2 u N3), distinct children -> distinct path vertices;
 (b) #non-free z in N(h)-v1 <= |P n N2| - 1;
 (c) sum_{free z}(deg z - 1) <= sum_{P n N2} s + sum_{P n N3} u."""
import random, sys, itertools
from collections import deque
def rand_g5(n, tries, rng):
    adj=[set() for _ in range(n)]
    for _ in range(tries):
        a,b=rng.sample(range(n),2)
        if b in adj[a]: continue
        # adding ab must not create cycle of length <=4: dist(a,b) >= 4
        dist={a:0};q=deque([a]);ok=True
        while q:
            x=q.popleft()
            if dist[x]>=3: continue
            for y in adj[x]:
                if y not in dist:
                    dist[y]=dist[x]+1;q.append(y)
        if b in dist: continue
        adj[a].add(b);adj[b].add(a)
    return adj
def induced_paths_from(adj,h,maxlen):
    out=[]
    def rec(p,pset):
        out.append(list(p))
        if len(p)==maxlen: return
        x=p[-1]
        for y in adj[x]:
            if y in pset: continue
            if any(z in pset for z in adj[y] if z!=x): continue
            p.append(y);pset.add(y);rec(p,pset);p.pop();pset.discard(y)
    rec([h],{h});return out
def longest(adj):
    best=0
    for h in range(len(adj)):
        for p in induced_paths_from(adj,h,len(adj)): best=max(best,len(p))
    return best
def layers(adj,h):
    d={h:0};q=deque([h])
    while q:
        x=q.popleft()
        for y in adj[x]:
            if y not in d: d[y]=d[x]+1;q.append(y)
    return d
if __name__ == '__main__':
    rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    checked=fail=0
    for it in range(int(sys.argv[2]) if len(sys.argv)>2 else 300):
        n=rng.randint(10,18); adj=rand_g5(n,rng.randint(n,4*n),rng)
        L=longest(adj); k=L-1
        if k<3: continue
        for h in range(n):
            d=layers(adj,h)
            for P in induced_paths_from(adj,h,k):
                if len(P)!=k: continue
                Ps=set(P); v1=P[1]
                N2=[v for v in P if d.get(v)==2]; N3=[v for v in P if d.get(v)==3]
                free=[z for z in adj[h] if z!=v1 and not (adj[z]&(Ps-{h}))]
                nonfree=len(adj[h])-1-len(free)
                checked+=1
                ok = nonfree <= max(len(N2)-1,0)
                lhs=0
                for z in free:
                    used=set()
                    for y in adj[z]-{h}:
                        t=[v for v in adj[y] if v in Ps]
                        tt=[v for v in t if d[v] in (2,3)]
                        if not tt or len(t)!=len(tt): ok=False
                        for v in tt:
                            if v in used: ok=False
                            used.add(v)
                    lhs+=len(adj[z])-1
                rhs=sum(len([x for x in adj[v] if d[x]==2]) for v in N2)+sum(len([x for x in adj[v] if d[x]==2]) for v in N3)
                if lhs>rhs: ok=False
                if not ok:
                    fail+=1
                    if fail<=3: print("FAIL",n,k,h,P,[sorted(a) for a in adj])
    print("paths checked",checked,"failures",fail)
