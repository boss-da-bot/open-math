import random, sys
def gen(n, seed, tri=True):
    r=random.Random(seed); adj=[set() for _ in range(n)]
    pairs=[(i,j) for i in range(n) for j in range(i+1,n)]; r.shuffle(pairs)
    for a,b in pairs:
        # adding ab creates C4 iff exists path a-u-v-b (u!=b,v!=a) i.e. N(a) and N(b) neighbourhoods linked, or common nbr count issues
        ok=True
        if not tri and adj[a]&adj[b]: ok=False
        if ok:
            for u in adj[a]:
                if u==b: continue
                if (adj[u]&adj[b])-{a}: ok=False;break
        if ok:
            adj[a].add(b); adj[b].add(a)
    return adj
n=int(sys.argv[1]); seed=int(sys.argv[2]); tri=sys.argv[3]=='1'
adj=gen(n,seed,tri)
E=[(a,b) for a in range(n) for b in adj[a] if a<b]
print(n,len(E))
for a,b in E: print(a,b)
