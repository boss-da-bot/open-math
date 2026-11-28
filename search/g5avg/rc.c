// min over (G,v) of n*L(v) - 2m, girth>=5 connected; also with delta>=2: n*L(v)-2m - n
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; long cnt=0; int mn=999, mn2=999;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int m2=0; for(int a=0;a<n;a++) m2+=__builtin_popcount(adj[a]);
    for(int v=0;v<n;v++){best=0; dfs(v,1u<<v,0,1); int q=n*best-m2; if(q<mn){mn=q; printf("n*L-2m=%d n%d L%d 2m%d v%d %s",q,n,best,m2,v,s);} int q2=n*(best-1)-m2; if(q2<mn2){mn2=q2; printf("  n*(L-1)-2m=%d n%d L%d 2m%d v%d deg%d %s",q2,n,best,m2,v,__builtin_popcount(adj[v]),s);} }
    cnt++; }
  printf("graphs %ld min nL-2m %d min n(L-1)-2m %d\n",cnt,mn,mn2); }
