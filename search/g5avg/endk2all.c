// girth>=5: blocked neighbours of an end <= k-3, so N_{k+1} >= sum over k-paths of (deg(end)-k+2) = N_k (A_k-k+2).
// k1 = first k with A_k <= k-2 (or N_k = 0). Then N_j > 0 for all j <= k1, so path >= k1. Report min (k1 - avgdeg) over cyclic graphs; G5 would follow from k1 >= avgdeg+2.
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; double N[34], S[34];
void dfs(int v,U inpath,U forb,int len){ N[len]+=1; S[len]+=__builtin_popcount(adj[v]); U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; double mn=99; long cnt=0,bad=0;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int m2=0; for(int a=0;a<n;a++) m2+=__builtin_popcount(adj[a]); double ad=(double)m2/n;
    memset(N,0,sizeof N); memset(S,0,sizeof S); for(int v=0;v<n;v++) dfs(v,1u<<v,0,1);
    int k1=1; while(k1<=n && N[k1]>0 && S[k1] > (k1-2)*N[k1]+1e-9) k1++;
    if(N[k1]==0) k1--; // path length reached
    if(m2/2<n) continue; cnt++; double q=k1-ad-2; if(q<-1e-9) bad++;
    if(q<-1e-9) printf("BAD %s",s); if(q<mn){mn=q; int P=0; while(P+1<=n && N[P+1]>0) P++; printf("k1-avg-2 %.3f k1 %d ad %.3f path %d %s",q,k1,ad,P,s); fflush(stdout);} }
  printf("graphs %ld violations %ld min %.3f\n",cnt,bad,mn); }
