// Random search for counterexamples to WOWII 84 with a leaf (mindeg 1) and rad >= 3.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n; unsigned adj[32];
static unsigned long long s=88172645463325252ULL; static unsigned long long rnd(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
static int conn(unsigned m){ if(!m) return 0; unsigned seen=m&-m, fr=seen; while(fr){unsigned nf=0; while(fr){int b=__builtin_ctz(fr); fr&=fr-1; nf|=adj[b];} nf&=m&~seen; seen|=nf; fr=nf;} return seen==m;}
static int ecc(int v){unsigned seen=1u<<v,fr=seen;int e=0;while(1){unsigned nf=0;for(unsigned f=fr;f;f&=f-1)nf|=adj[__builtin_ctz(f)];nf&=~seen&((1u<<n)-1);if(!nf)break;seen|=nf;fr=nf;e++;}return seen==((1u<<n)-1)?e:-1;}
int main(int argc,char**argv){ long iters=atol(argv[1]); s+=atol(argv[2]); long cand=0,fail=0;
 for(long it=0;it<iters;it++){
   n=10+rnd()%9; memset(adj,0,sizeof adj);
   int m=n-1; // vertex m will be pendant
   int mode=rnd()%3; int k=1+rnd()%3; int pp=20+rnd()%70;
   for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){ int d=j-i; if(mode<2){ if(d>m-d)d=m-d; if(d<=k && (int)(rnd()%100)<pp){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
      else { if((int)(rnd()%100)<(pp/8+2)){adj[i]|=1u<<j;adj[j]|=1u<<i;} } }
   int x=rnd()%m; adj[x]|=1u<<m; adj[m]=1u<<x;
   int md=99; for(int v=0;v<n;v++){int d=__builtin_popcount(adj[v]); if(d<md)md=d;} if(md!=1) continue;
   int rad=99,bad=0; for(int v=0;v<n;v++){int e=ecc(v); if(e<0){bad=1;break;} if(e<rad)rad=e;} if(bad||rad<3) continue;
   cand++; int need=2*rad, ok=0;
   for(unsigned mm=1;mm<(1u<<n)&&!ok;mm++){ int c=__builtin_popcount(mm); if(c<need) continue;
      int e=0; for(unsigned f=mm;f;f&=f-1) e+=__builtin_popcount(adj[__builtin_ctz(f)]&mm); e/=2;
      if(e==c-1 && conn(mm)) ok=1; }
   if(!ok){fail++; printf("CEX n=%d rad=%d:",n,rad); for(int v=0;v<n;v++)printf(" %x",adj[v]); printf("\n"); fflush(stdout);}
 }
 printf("cand %ld fail %ld\n",cand,fail);
}
