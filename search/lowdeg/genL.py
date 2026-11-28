# genL.py: start states for the near-centre lemma search (gameL with NC=3).
# Vertices: 0=v, 1..NU = U (pairwise non-adjacent nbrs of v), z = u1 = 1, then a geodesic z=g0,g1,g2,g3,g4=y
# (g1 may be v; g2 may be some u_j when g1=v). Centres: v, z, y. All C4-free patterns of the new vertices'
# adjacency to {v, U} and all consistent exact distance labels (cap 6, diam <= 6 since P8-free) are emitted.
# Mode "real": instead realise such states inside real graphs (g6 on stdin), for the soundness check.
import sys, itertools
from collections import deque
NU=int(sys.argv[1]); mode=sys.argv[2] if len(sys.argv)>2 else 'gen'
def c4free(adj,k):
    for a in range(k):
        for b in range(a+1,k):
            if bin(adj[a]&adj[b]).count('1')>=2: return False
    return True
def bfsd(adj,k,s):
    d=[99]*k; d[s]=0; q=deque([s])
    while q:
        x=q.popleft()
        for y in range(k):
            if adj[x]>>y&1 and d[y]==99: d[y]=d[x]+1; q.append(y)
    return d
def emit(adj,labs,cen,k):
    print(" ".join(map(str,[k,NU,*cen,6,6,6,*adj[:k],*[labs[u][i] for u in range(k) for i in range(3)]])))
if mode=='gen':
    out=0
    for g1v in (0,1):
      for g2u in ([None] if not g1v else [None]+list(range(2,NU+1))):
        verts=list(range(NU+1)); adj=[0]*12
        def E(a,b): adj[a]|=1<<b; adj[b]|=1<<a
        for i in range(1,NU+1): E(0,i)
        g=[1]; k=NU+1
        if g1v: g.append(0)
        else: g.append(k); k+=1
        if g2u is not None: g.append(g2u)
        else:
            if len(g)<3: g.append(k); k+=1
        while len(g)<5: g.append(k); k+=1
        for i in range(4):
            if not (adj[g[i]]>>g[i+1]&1): E(g[i],g[i+1])
        new=[x for x in g if x>NU]
        old=list(range(NU+1))
        # candidate extra edges new-old (z-label constraints), plus no chords on the geodesic
        zl={0:1,1:0}; 
        for j in range(2,NU+1): zl[j]=2
        for i,x in enumerate(g): zl[x]=i
        cand=[(x,o) for x in new for o in old if not (adj[x]>>o&1) and abs(zl[x]-zl[o])<=1 and o!=1]
        for r in range(len(cand)+1):
          for C in itertools.combinations(cand,r):
            A=adj[:]
            for x,o in C: A[x]|=1<<o; A[o]|=1<<x
            if not c4free(A,k): continue
            dz=bfsd(A,k,1)
            if any(dz[x]!=zl[x] for x in range(k)): continue  # revealed graph distances can only be >= true; need zl exact consistency: revealed dist must be >= zl
            # labels to v: enumerate for new vertices; old: v=0,u=1. labels to y: enumerate for all non-geodesic
            y=g[4]; 
            free_v=[x for x in new]; free_y=[x for x in range(k) if x not in g]
            rv=bfsd(A,k,0); ry=bfsd(A,k,y)
            def rng(rd,lo): return range(max(lo,1),min(6,rd)+1)
            for LV in itertools.product(*[rng(rv[x],1) for x in free_v]):
              lv={0:0}; 
              for j in range(1,NU+1): lv[j]=1
              lv.update(dict(zip(free_v,LV)))
              if any(A[a]>>b&1 and abs(lv[a]-lv[b])>1 for a in range(k) for b in range(k)): continue
              if any(lv[x]==1 and not A[0]>>x&1 for x in range(1,k)): continue
              for LY in itertools.product(*[rng(ry[x],1) for x in free_y]):
                ly={x:4-i for i,x in enumerate(g)}; ly.update(dict(zip(free_y,LY)))
                if any(A[a]>>b&1 and abs(ly[a]-ly[b])>1 for a in range(k) for b in range(k)): continue
                if any(ly[x]==1 and not A[y]>>x&1 for x in range(k) if x!=y): continue
                labs=[[lv[u],zl[u],ly[u]] for u in range(k)]
                ok=all(abs(labs[u][i]-labs[u][j])<=labs[[0,1,y][i]][j]<=labs[u][i]+labs[u][j] for u in range(k) for i in range(3) for j in range(3))
                if not ok: continue
                emit(A,labs,[0,1,y],k); out+=1
    print(out,file=sys.stderr)
else:
    sys.setrecursionlimit(10000)
    exec(open('regress848.py').read().split("out=open")[0].split("import sys")[1].replace(", itertools",""))
    CAPN=int(sys.argv[3]); cnt=0
    for line in sys.stdin:
        A=dec(line.split()[0]); n=len(A); D=[bfs(A,v) for v in range(n)]; ecc=[max(d) for d in D]
        deg=[len(x) for x in A]; t=[sum(1 for x in A[v] for yy in A[v] if x<yy and yy in A[x]) for v in range(n)]
        a=[deg[v]-t[v] for v in range(n)]; per=0
        for v in range(n):
          N2=[u for u in A[v] if a[u]>=2]
          for U in itertools.combinations(N2,NU):
            if any(b in A[c] for b,c in itertools.combinations(U,2)): continue
            for z in U:
              ys=[w for w in range(n) if D[z][w]==4]
              if not ys: continue
              y=ys[0]; path=[y]
              while path[-1]!=z: path.append(next(w for w in A[path[-1]] if D[z][w]==D[z][path[-1]]-1))
              geo=path[::-1]
              Uo=[z]+[u for u in U if u!=z]; verts=[v]+Uo+[w for w in geo if w not in [v]+Uo]
              idx={w:i for i,w in enumerate(verts)}
              adjm=[sum(1<<idx[w] for w in A[u] if w in idx) for u in verts]
              print(" ".join(map(str,[len(verts),NU,0,1,idx[y],6,6,6,*adjm,*[D[c][u] for u in verts for c in (v,z,y)]]))); cnt+=1; per+=1
              if per>=CAPN: break
            if per>=CAPN: break
          if per>=CAPN: break
    print(cnt,file=sys.stderr)
