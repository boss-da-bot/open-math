import sys, math, subprocess
from functools import lru_cache
def parse_g6(s):
    s=s.strip(); n=ord(s[0])-63; bits=[]
    for c in s[1:]:
        v=ord(c)-63
        bits += [(v>>(5-i))&1 for i in range(6)]
    adj=[0]*n; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: adj[i]|=1<<j; adj[j]|=1<<i
            k+=1
    return n,adj
pc=lambda x: bin(x).count('1')
def conn(mask,adj):
    if mask==0: return False
    start=mask&-mask; seen=start; fr=start
    while fr:
        nf=0
        m=fr
        while m:
            b=m&-m; m^=b; nf|=adj[b.bit_length()-1]
        nf&=mask&~seen; seen|=nf; fr=nf
    return seen==mask
def ncomp(mask,adj):
    c=0; rest=mask
    while rest:
        start=rest&-rest; seen=start; fr=start
        while fr:
            nf=0; m=fr
            while m:
                b=m&-m; m^=b; nf|=adj[b.bit_length()-1]
            nf&=mask&~seen; seen|=nf; fr=nf
        rest&=~seen; c+=1
    return c
def edges(mask,adj):
    e=0; m=mask
    while m:
        b=m&-m; m^=b; e+=pc(adj[b.bit_length()-1]&mask)
    return e//2
def alpha(mask,adj):
    if mask==0: return 0
    v=(mask&-mask).bit_length()-1
    a=alpha(mask&~(1<<v),adj)
    b=1+alpha(mask&~(1<<v)&~adj[v],adj)
    return max(a,b)
def dists(n,adj):
    D=[]
    for s in range(n):
        d=[-1]*n; d[s]=0; fr=[s]
        while fr:
            nf=[]
            for u in fr:
                for w in range(n):
                    if adj[u]>>w&1 and d[w]<0: d[w]=d[u]+1; nf.append(w)
            fr=nf
        D.append(d)
    return D
def bip(mask,adj):
    col={}
    for s in range(len(adj)):
        if not mask>>s&1 or s in col: continue
        col[s]=0; st=[s]
        while st:
            u=st.pop()
            for w in range(len(adj)):
                if mask>>w&1 and adj[u]>>w&1:
                    if w not in col: col[w]=1-col[u]; st.append(w)
                    elif col[w]==col[u]: return False
    return True
def pathcover(n,adj):
    INF=99; full=(1<<n)-1
    # f[mask][v]: min paths covering mask, current path ends at v
    f=[[INF]*n for _ in range(1<<n)]
    for v in range(n): f[1<<v][v]=1
    for mask in range(1,1<<n):
        row=f[mask]
        for v in range(n):
            c=row[v]
            if c>=INF: continue
            for u in range(n):
                if mask>>u&1: continue
                nm=mask|1<<u
                cc=c if adj[v]>>u&1 else c+1
                if cc<f[nm][u]: f[nm][u]=cc
    return min(f[full])
def residue(degs):
    d=sorted(degs,reverse=True)
    while d and d[0]>0:
        k=d[0]; rest=d[1:]
        rest=[x-1 if i<k else x for i,x in enumerate(rest)]
        if min(rest+[0])<0: return None
        d=sorted(rest,reverse=True)
    return len(d)
def kappa(n,adj):
    full=(1<<n)-1; best=n-1
    for S in range(1<<n):
        if pc(S)<best and not conn(full&~S,adj): best=pc(S)
    return best
def analyze(n,adj):
    full=(1<<n)-1
    R={}
    tree=forest=bipm=ipath=0
    for s in range(1,1<<n):
        k=pc(s); e=edges(s,adj); c=ncomp(s,adj)
        if e==k-c:
            forest=max(forest,k)
            if c==1:
                tree=max(tree,k)
                if all(pc(adj[v]&s)<=2 for v in range(n) if s>>v&1): ipath=max(ipath,k)
        if k>bipm and bip(s,adj): bipm=k
    D=dists(n,adj); ecc=[max(r) for r in D]
    degs=[pc(a) for a in adj]
    R.update(n=n,tree=tree,forest=forest,b=bipm,path=ipath,ecc=ecc,rad=min(ecc),diam=max(ecc),
      alpha=alpha(full,adj),L=[alpha(adj[v],adj) for v in range(n)],
      distEven=[sum(1 for w in range(n) if D[v][w]%2==0) for v in range(n)],
      degs=degs,res=residue(degs),pcn=pathcover(n,adj),
      hasC4=any(True for a in range(n) for b in range(n) for c in range(n) for d in range(n)
        if len({a,b,c,d})==4 and adj[a]>>b&1 and adj[b]>>c&1 and adj[c]>>d&1 and adj[d]>>a&1))
    return R
EPS=1e-9
def checks(n,adj,R):
    out=[]
    L=R['L']; maxL=max(L); avgL=sum(L)/n
    if not R['pcn']: pass
    # 40
    if math.ceil((R['pcn']+R['b']+1)/2 - EPS) > R['forest']: out.append(40)
    # 61
    if R['res']+math.ceil(R['diam']/3-EPS) > R['forest']: out.append(61)
    # 72
    if math.ceil(sum(R['ecc'])/n + maxL/3 - EPS) > R['tree']: out.append(72)
    # 84
    md=min(R['degs'])
    if md>0 and 2*R['rad']/md > R['tree']+EPS: out.append(84)
    # 96
    if R['alpha'] > 1+min(R['distEven'])*(maxL-1)+EPS: out.append(96)
    # 133
    cC4=0 if R['hasC4'] else 1
    if R['rad'] + avgL**cC4 > R['path']+EPS: out.append(133)
    # 189
    sig=sorted(R['degs'])[1]
    if max(R['distEven'])<=1+sig and R['pcn']>1: out.append(189)
    # 199
    if R['pcn']>1:
        k=kappa(n,adj)
        if R['tree']-2<=k: out.append(199)
    return out
if __name__=='__main__':
    nmin,nmax=int(sys.argv[1]),int(sys.argv[2])
    for n in range(nmin,nmax+1):
        cnt={}
        p=subprocess.Popen(['nauty-geng','-cq',str(n)],stdout=subprocess.PIPE,text=True)
        tot=0
        for line in p.stdout:
            tot+=1
            nn,adj=parse_g6(line); R=analyze(nn,adj)
            for c in checks(nn,adj,R):
                cnt[c]=cnt.get(c,0)+1
                if cnt[c]<=3: print('CEX',c,line.strip(),flush=True)
        print('n',n,'graphs',tot,'fails',cnt,flush=True)
