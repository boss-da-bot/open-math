#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; long cnt=0,viol=0; int minsl=99;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int r=99,dl=99; for(int s0=0;s0<n;s0++){ U seen=1u<<s0,fr=seen; int d=0; while(1){U nf=0,m=fr; while(m){int b=__builtin_ctz(m);m&=m-1;nf|=adj[b];} nf&=~seen; if(!nf)break; seen|=nf; fr=nf; d++;} if(d<r)r=d; int dg=__builtin_popcount(adj[s0]); if(dg<dl)dl=dg;}
    best=0; for(int v=0;v<n;v++) dfs(v,1u<<v,0,1); cnt++;
    int sl=best-(r+dl); if(sl<minsl){minsl=sl; printf("new min slack %d: %s r=%d delta=%d path=%d",sl,s,r,dl,best);} if(sl<0) viol++; }
  printf("graphs %ld viol(path<rad+delta) %ld minslack %d\n",cnt,viol,minsl); }
