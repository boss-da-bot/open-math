#include <stdio.h>
#include <string.h>
typedef unsigned int U;
int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; if(best>=8)return; U c=adj[v]&~inpath&~forb;
  while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; long tot=0,p8f=0;
 while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0; char*p=s+1; int x=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
  tot++; best=0; for(int v=0;v<n&&best<8;v++) dfs(v,1u<<v,0,1);
  if(best>=8) continue; p8f++;
  int mx=0,sd=0; for(int v=0;v<n;v++){int d=__builtin_popcount(adj[v]); sd+=d; if(d>mx)mx=d;}
  printf("P8F n=%d maxdeg=%d sumdeg=%d 4n=%d path=%d %s",n,mx,sd,4*n,best,s);
 }
 fprintf(stderr,"tot %ld p8free %ld\n",tot,p8f);
}
