// as endk2 but report min slack (k1-avgdeg-2) in avgdeg buckets [2,2.5),[2.5,3),[3,4),[4,5),[5,inf); also path-avgdeg-2.
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; double N[34], S[34];
void dfs(int v,U inpath,U forb,int len){ N[len]+=1; S[len]+=__builtin_popcount(adj[v]); U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; double mn[5],mp[5]; long c[5]={0}; char ws[5][256]; for(int i=0;i<5;i++){mn[i]=mp[i]=99;}
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int m2=0; for(int a=0;a<n;a++) m2+=__builtin_popcount(adj[a]); double ad=(double)m2/n; if(m2/2<n) continue;
    memset(N,0,sizeof N); memset(S,0,sizeof S); for(int v=0;v<n;v++) dfs(v,1u<<v,0,1);
    int k1=1; while(k1<=n && N[k1]>0 && S[k1] > (k1-2)*N[k1]+1e-9) k1++; if(N[k1]==0) k1--;
    int P=0; while(P+1<=n && N[P+1]>0) P++;
    int b= ad<2.5?0: ad<3?1: ad<4?2: ad<5?3:4; c[b]++;
    if(ad>2.0001 && k1-ad-2<mn[b]){mn[b]=k1-ad-2; strcpy(ws[b],s);} if(ad>2.0001&&P-ad-2<mp[b]) mp[b]=P-ad-2; }
  for(int b=0;b<5;b++) printf("bucket %d count %ld min k1 slack %.3f min path slack %.3f %s",b,c[b],mn[b],mp[b],c[b]?ws[b]:"\n"); }
