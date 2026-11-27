#include <stdio.h>
#include <string.h>
typedef unsigned int U;
int n; U adj[32];
int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; if(best>=7)return; U c=adj[v]&~inpath&~forb;
  while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; long tot=0,cores=0;
 while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0; char*p=s+1; int x=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
  int ok=1, E2=0, T3=0, mx=0;
  for(int v=0;v<n&&ok;v++){ int d=__builtin_popcount(adj[v]); int t=0; U m=adj[v]; while(m){int u=__builtin_ctz(m);m&=m-1; t+=__builtin_popcount(adj[u]&adj[v]);} t/=2;
    if(d<=1 || (d<=3&&t>=1) || (d==4&&t>=2)) ok=0; E2+=d; T3+=t; if(d-t>mx)mx=d-t; }
  if(ok){ for(int x=0;x<n&&ok;x++) if(__builtin_popcount(adj[x])==2){ U m=adj[x]; while(m){int y=__builtin_ctz(m); m&=m-1; if(__builtin_popcount(adj[y])==2) ok=0;} } }
  if(!ok) continue;
  best=0; for(int v=0;v<n&&best<7;v++) dfs(v,1u<<v,0,1);
  if(best>=7) continue;
  cores++; printf("CORE n=%d sumA=%d 3n=%d maxA=%d %s",n,E2-T3,3*n,mx,s);
 }
 fprintf(stderr,"cores %ld\n",cores);
}
