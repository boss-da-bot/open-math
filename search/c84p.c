// Exhaustive check of WOWII 84 (tree(G) >= 2 rad / mindeg) on g6 input.
// Only graphs with mindeg==1 and rad>=3 need checking (other cases proven).
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
int n; unsigned adj[32];
static int conn(unsigned m){ if(!m) return 0; unsigned seen=m&-m, fr=seen; while(fr){unsigned nf=0; while(fr){int b=__builtin_ctz(fr); fr&=fr-1; nf|=adj[b];} nf&=m&~seen; seen|=nf; fr=nf;} return seen==m;}
int main(){
  char s[256]; long tot=0,cand=0,fail=0;
  while(fgets(s,sizeof s,stdin)){
    tot++; n=s[0]-63; memset(adj,0,sizeof adj);
    int k=0,len=strlen(s); 
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){int byte=1+k/6,bit=5-k%6; if(((s[byte]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++;}
    int n0=n; unsigned adj0[32]; memcpy(adj0,adj,sizeof adj);
    for(int x=0;x<n0;x++){ memcpy(adj,adj0,sizeof adj); n=n0+1; adj[x]|=1u<<n0; adj[n0]=1u<<x;
    int md=99; for(int v=0;v<n;v++){int d=__builtin_popcount(adj[v]); if(d<md)md=d;}
    if(md!=1) continue; tot++;
    int rad=99; for(int v=0;v<n;v++){ unsigned seen=1u<<v,fr=seen; int e=0; while(1){unsigned nf=0; for(unsigned f=fr;f;f&=f-1) nf|=adj[__builtin_ctz(f)]; nf&=~seen; if(!nf)break; seen|=nf; fr=nf; e++;} if(e<rad)rad=e;}
    if(rad<3) continue;
    cand++;
    int need=2*rad, ok=0;
    for(unsigned m=1;m<(1u<<n)&&!ok;m++){ int c=__builtin_popcount(m); if(c<need) continue;
      int e=0; for(unsigned f=m;f;f&=f-1) e+=__builtin_popcount(adj[__builtin_ctz(f)]&m); e/=2;
      if(e==c-1 && conn(m)) ok=1; }
    if(!ok){ fail++; if(fail<=5) printf("CEX H=%s x=%d\n",s,x); }
  }}
  printf("total %ld candidates(md=1,rad>=3) %ld fails %ld\n",tot,cand,fail);
}
