#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; double mn=99; long cnt=0;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int m2=0; for(int a=0;a<n;a++) m2+=__builtin_popcount(adj[a]); if(m2/2<n) continue; cnt++;
    for(int v=0;v<n;v++){best=0; dfs(v,1u<<v,0,1); double q=best-(double)(m2+2)/n; if(q<mn){mn=q; printf("cyclic min L-(2m+2)/n %.3f n%d L%d %s",q,n,best,s);} } }
  printf("cyclic graphs %ld min %.3f\n",cnt,mn); }
