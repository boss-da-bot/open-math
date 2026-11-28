# Print the winning strategy of game_ord2 (ENDTF=2) as a readable tree.
import os,sys
os.environ.setdefault('ENDTF','2')
sys.argv=['x','3','4','8',os.environ.get('SD','6'),'0',os.environ.get('SD','6')]
import game_ord3 as g
names={0:'q0',1:'q1',2:'q2',3:'q3',4:'q4'}
def nm(i): return names.get(i,'v%d'%i)
def path_of(adj,t):
    k=len(adj)
    def ext(p,blocked):
        if len(p)>=t: return p
        last=p[-1]; m=adj[last]&~blocked; nb=blocked|adj[last]
        while m:
            w=(m&-m).bit_length()-1; m&=m-1
            r=ext(p+[w],nb|(1<<w))
            if r: return r
        return None
    for s in range(k):
        r=ext([s],1<<s)
        if r: return r
def show(adj,depth,ind):
    if g.has_ip(adj,len(adj),8):
        print(ind+"P8: "+" ".join(nm(x) for x in path_of(adj,8))); return
    sc=[g.lip_end(adj,v) for v in range(len(adj))]
    for v in sorted(range(len(adj)),key=lambda v:-sc[v]):
        if bin(adj[v]).count('1')<3 and g.all_ok(adj,v,depth):
            k=len(adj)
            print(ind+f"reveal new neighbour {nm(k)} of {nm(v)}")
            for Sm in g.options(adj,v):
                nadj=list(adj)+[Sm]
                for u in range(k):
                    if Sm>>u&1: nadj[u]|=1<<k
                if g.dist(nadj,0,4)<4: continue
                print(ind+f"  case N({nm(k)}) in revealed = {{{','.join(nm(u) for u in range(k) if Sm>>u&1)}}}:")
                show(nadj,depth-1,ind+"    ")
            return
    print(ind+"??")
adj=[0]*5
for i in range(4): adj[i]|=1<<(i+1); adj[i+1]|=1<<i
show(adj,int(os.environ.get('SD','6')),"")
