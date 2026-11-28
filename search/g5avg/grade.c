// graded chain: H_s=V, H_{j} = {v : |N(v) ∩ H_{j+1}| >= j}, need H_1 nonempty. smax vs avgdeg.
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int ok(int s){ U all=(n==32)?~0u:((1u<<n)-1); U H=all; for(int j=s-1;j>=1;j--){ U nh=0; for(int v=0;v<n;v++) if(__builtin_popcount(adj[v]&H)>=j) nh|=1u<<v; H=nh; if(!H) return 0;} return 1; }
int main(int argc,char**argv){ char s[256]; double mn=99, mn2=99; long cnt=0;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int m2=0; for(int a=0;a<n;a++) m2+=__builtin_popcount(adj[a]); double ad=(double)m2/n;
    int sm=1; while(sm<n && ok(sm+1)) sm++;
    cnt++; double q=sm-ad; if(q<mn){mn=q; best=0; for(int v=0;v<n;v++) dfs(v,1u<<v,0,1); printf("smax-avg %.3f smax%d ad%.3f path%d %s",q,sm,ad,best,s);} }
  printf("graphs %ld min smax-avgdeg %.3f\n",cnt,mn); }
