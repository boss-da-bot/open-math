// Rooted G5 test: girth>=5, min degree>=2, cyclic: min over v of L(v) - avgdeg - 2, L(v) = max order of an induced path starting at v.
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best) best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; double mn=99; long cnt=0,bad=0;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int m2=0; for(int a=0;a<n;a++) m2+=__builtin_popcount(adj[a]); if(m2/2<n) continue; double ad=(double)m2/n;
    int mL=99; for(int v=0;v<n;v++){best=0; dfs(v,1u<<v,0,1); if(best<mL) mL=best;}
    cnt++; double q=mL-ad-2; if(q<-1e-9) bad++; if(q<mn){mn=q; printf("minL-avg-2 %.3f ad %.3f %s",q,ad,s); fflush(stdout);} }
  printf("graphs %ld bad %ld min %.3f\n",cnt,bad,mn); }
