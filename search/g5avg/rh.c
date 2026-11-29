// RH test (girth>=5, min degree>=2, cyclic). D = ceil(avgdeg). End lemma: a path starting at x of D+1 vertices extends at x when deg(x) >= D.
// (a) every x with deg >= D has L(x) >= D+1   (b) some x with deg >= D has L(x) >= D+1   (c) every max-degree x has L(x) >= D+1
#include <stdio.h>
#include <string.h>
#include <math.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best) best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; long cnt=0,ba=0,bb=0,bc=0; int pa=0,pc=0;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int m2=0,Dl=0; for(int a=0;a<n;a++){int d=__builtin_popcount(adj[a]); m2+=d; if(d>Dl)Dl=d;} if(m2/2<n) continue;
    int D=(m2+n-1)/n; int A=1,B=0,C=1;
    for(int v=0;v<n;v++){ int d=__builtin_popcount(adj[v]); if(d<D) continue; best=0; dfs(v,1u<<v,0,1);
      if(best>=D+1) B=1; else { A=0; if(d==Dl) C=0; } }
    cnt++; if(!A){ba++; if(pa<3){printf("a-fail %s",s);pa++;}} if(!B){bb++; printf("B-FAIL %s",s);} if(!C){bc++; if(pc<3){printf("c-fail %s",s);pc++;}} }
  printf("graphs %ld fail(a) %ld fail(b) %ld fail(c) %ld\n",cnt,ba,bb,bc); }
