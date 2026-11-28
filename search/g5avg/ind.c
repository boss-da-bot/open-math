// test inductive step: exists u in N(v): n*(n_u + 2e_u + 2) >= n_u*(2m+2), G_u = comp of u in G-(N[v]\{u})
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32];
U comp(U alive,int s){ U seen=1u<<s,fr=seen; while(fr){U nf=0,m=fr; while(m){int b=__builtin_ctz(m);m&=m-1;nf|=adj[b];} nf&=alive&~seen; seen|=nf; fr=nf;} return seen; }
int main(){ char s[256]; long cnt=0,bad=0;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int m2=0; for(int a=0;a<n;a++) m2+=__builtin_popcount(adj[a]); U all=(n==32)?~0u:((1u<<n)-1);
    for(int v=0;v<n;v++){ int ok=0; U Nv=adj[v]; U t=Nv; while(t){int u=__builtin_ctz(t);t&=t-1; U alive=all&~(1u<<v)&~(Nv&~(1u<<u)); U C=comp(alive,u); int nu=__builtin_popcount(C), e2=0; U c2=C; while(c2){int a=__builtin_ctz(c2);c2&=c2-1; e2+=__builtin_popcount(adj[a]&C);} 
        if(nu==1 ? (2L*n >= m2+2) : ((long)n*(nu+e2+2) >= (long)nu*(m2+2))) {ok=1;break;} }
      if(!ok){bad++; if(bad<6) printf("FAIL v%d deg%d %s",v,__builtin_popcount(Nv),s);} }
    cnt++; }
  printf("graphs %ld bad %ld\n",cnt,bad); }
