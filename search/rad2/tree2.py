# rad-2 girth-5 graphs: centre c, D children x_i, each with t grandchildren; random girth-5 process inside layer 2
import sys, random, math, networkx as nx
D,t,seed=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); out=sys.argv[4]
rnd=random.Random(seed); n=1+D+D*t; adj=[set() for _ in range(n)]
def add(a,b): adj[a].add(b); adj[b].add(a)
for i in range(D):
    add(0,1+i)
    for j in range(t): add(1+i, 1+D+i*t+j)
L2=list(range(1+D,n)); pairs=[(a,b) for a in L2 for b in L2 if a<b and (a-1-D)//t!=(b-1-D)//t]; rnd.shuffle(pairs)
for a,b in pairs:
    if adj[a]&adj[b] or any(adj[x]&adj[b] for x in adj[a]): continue
    add(a,b)
G=nx.Graph(); G.add_edges_from((i,j) for i in range(n) for j in adj[i] if i<j)
deg=[d for _,d in G.degree]; ad=2*G.number_of_edges()/n; k=max(nx.core_number(G).values())
l=ad # girth 5: lambda = deg
print(out,'n',n,'rad',nx.radius(G),'girth',nx.girth(G),'delta',min(deg),'degen',k,'l %.3f'%l,'gap %.3f'%(l-max(4,min(deg),k,math.floor(ad/2)+1)))
open(out,'w').write(f"{n} {G.number_of_edges()}\n"+"".join(f"{a} {b}\n" for a,b in G.edges()))
