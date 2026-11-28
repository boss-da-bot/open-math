// for each k: N_k = #ordered induced paths with k vertices, S_k = sum of deg(end). k0 = first k with S_k <= (k-1) N_k. report min (k0 - avgdeg)
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; double N[34], S[34];
void dfs(int v,U inpath,U forb,int len){ N[len]+=1; S[len]+=__builtin_popcount(adj[v]); U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; double mn=99; long cnt=0;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int m2=0; for(int a=0;a<n;a++) m2+=__builtin_popcount(adj[a]); double ad=(double)m2/n;
    memset(N,0,sizeof N); memset(S,0,sizeof S); for(int v=0;v<n;v++) dfs(v,1u<<v,0,1);
    int k0=1; while(k0<=n && N[k0]>0 && S[k0] > (k0-1)*N[k0]+1e-9) k0++;
    cnt++; double q=k0-ad; if(q<mn){mn=q; int P=0; while(P+1<=n && N[P+1]>0) P++; printf("k0-avg %.3f k0 %d ad %.3f path %d %s",q,k0,ad,P,s);} }
  printf("graphs %ld min k0-avgdeg %.3f\n",cnt,mn); }
