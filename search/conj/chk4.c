// Reads graph6. For connected C4-free graphs with rad >= 4 and no induced P8 (path <= 7), records the
// largest local independence number a(v) = deg(v) - t(v) (valid for C4-free) and the number of vertices of
// degree <= 2. Prints graphs with some a(v) >= 4 (tag BIG) and a histogram to stderr.
#include <stdio.h>
#include <string.h>
#include <stdint.h>
#include <stdlib.h>
typedef uint64_t u64;
static int n; static u64 adj[64]; static int best, target;
static void ext(int last,int len,u64 blocked){
  if(len>best)best=len; if(best>=target)return;
  u64 nb=blocked|adj[last]; u64 m=adj[last]&~blocked;
  while(m){int w=__builtin_ctzll(m); m&=m-1; ext(w,len+1,nb|(1ULL<<w)); if(best>=target)return;}
}
int main(){
  char s[4096]; long cnt=0,sel=0,hist[16]={0}; double maxl=0; long lowdeg=0;
  while(fgets(s,sizeof s,stdin)){
    char*p=s; n=*p++-63; memset(adj,0,sizeof adj);
    int k=6,x=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(k==6){x=*p++-63;k=0;} if(x&(32>>k)){adj[i]|=1ULL<<j;adj[j]|=1ULL<<i;} k++; }
    cnt++;
    int rad=99;
    for(int v=0;v<n;v++){u64 seen=1ULL<<v,fr=seen;int ec=0; while(seen!=((1ULL<<n)-1)){u64 nf=0; for(u64 m=fr;m;m&=m-1)nf|=adj[__builtin_ctzll(m)]; nf&=~seen; if(!nf){ec=99;break;} seen|=nf; fr=nf; ec++;} if(ec<rad)rad=ec;}
    if(rad<4||rad==99) continue;
    target=8; best=0; for(int v=0;v<n && best<target;v++) ext(v,1,1ULL<<v);
    if(best>=8) continue;
    sel++;
    int ma=0,sA=0,low=0;
    for(int v=0;v<n;v++){int d=__builtin_popcountll(adj[v]); int t=0; for(u64 m=adj[v];m;m&=m-1){int w=__builtin_ctzll(m); t+=__builtin_popcountll(adj[w]&adj[v]);} t/=2; int a=d-t; sA+=a; if(a>ma)ma=a; if(d<=2)low++;}
    hist[ma]++; if(low)lowdeg++;
    if((double)sA/n>maxl)maxl=(double)sA/n;
    if(ma>=4 || getenv("ALL")){ s[strcspn(s,"\n")]=0; printf("SEL %s n=%d maxa=%d l=%.3f low=%d\n",s,n,ma,(double)sA/n,low); fflush(stdout);}
  }
  fprintf(stderr,"checked %ld rad4P8free %ld withLowDeg %ld maxl %.3f hist",cnt,sel,lowdeg,maxl);
  for(int i=0;i<10;i++)fprintf(stderr," %d:%ld",i,hist[i]); fprintf(stderr,"\n"); return 0;
}
