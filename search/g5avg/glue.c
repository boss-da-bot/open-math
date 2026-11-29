// RH test on "flowers": k copies of a rooted girth-5 graph (R,r) glued at r, k large. Other vertices need degree >= 2 in R.
// Then avgdeg(G) -> 2m/(n-1) from below, D = ceil(2m/(n-1)), and L_G(r) = L_R(r). RH needs L_R(r) >= D+1.
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best) best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; long cnt=0,bad=0; double mn=99;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int m2=0,low=0,lv=-1; for(int a=0;a<n;a++){int d=__builtin_popcount(adj[a]); m2+=d; if(d<2){low++; lv=a;}} if(m2/2<n || low>1) continue;
    int D=(m2+(n-1)-1)/(n-1);
    for(int r=0;r<n;r++){ if(low==1 && r!=lv) continue; best=0; dfs(r,1u<<r,0,1); cnt++; double q=best-(double)m2/(n-1)-1;
      if(best<D+1){bad++; printf("FAIL r=%d L=%d D=%d %s",r,best,D,s);} if(q<mn){mn=q; printf("min slack %.3f r=%d L=%d 2m/(n-1)=%.3f %s",q,r,best,(double)m2/(n-1),s); fflush(stdout);} } }
  printf("rooted graphs %ld fail %ld\n",cnt,bad); }
