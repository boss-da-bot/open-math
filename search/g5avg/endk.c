// girth>=5 graphs: A_k = avg deg(end) over ordered induced k-paths. Test claim A_k >= avgdeg for all k with k <= avgdeg+2 (k < avgdeg+3) and N_k>0.
// If the claim holds, N_{k+1} >= N_k (A_k - k + 2) gives an induced path on the largest integer < avgdeg+3 vertices.
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; double N[34], S[34];
void dfs(int v,U inpath,U forb,int len){ N[len]+=1; S[len]+=__builtin_popcount(adj[v]); U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; double mn=99, mnr=99; long cnt=0,bad=0;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int m2=0; for(int a=0;a<n;a++) m2+=__builtin_popcount(adj[a]); double ad=(double)m2/n;
    memset(N,0,sizeof N); memset(S,0,sizeof S); for(int v=0;v<n;v++) dfs(v,1u<<v,0,1);
    cnt++; double worst=99; int wk=0;
    for(int k=1;k<n && k<ad+3-1e-9 && N[k]>0;k++){ double q=S[k]/N[k]-ad; if(q<worst){worst=q;wk=k;} }
    // ratio test: product bound N_{k+1}/N_k vs (A_k-k+2)
    if(worst<-1e-9) bad++;
    if(worst<mn){mn=worst; int P=0; while(P+1<=n && N[P+1]>0) P++; printf("A_k-avg %.3f at k %d ad %.3f path %d %s",worst,wk,ad,P,s); fflush(stdout);} }
  printf("graphs %ld violations %ld min %.3f\n",cnt,bad,mn); }
