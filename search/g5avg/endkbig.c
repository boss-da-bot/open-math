// Edge-list input: blocks "n m" then m edges. n<=256. Counts ordered induced k-paths only up to depth K=floor(avgdeg+2)+1.
// Reports k1 (first k with A_k <= k-2, capped at K) - avgdeg - 2. Claim: >= 0 for girth>=5, min degree>=2, connected.
#include <stdio.h>
#include <string.h>
#define W 4
typedef unsigned long long L; int n,K; L adj[256][W]; int deg[256]; double N[64],S[64];
static inline int tst(const L*b,int i){return (b[i>>6]>>(i&63))&1;}
void dfs(int v,L*in,L*forb,int len){ N[len]+=1; S[len]+=deg[v]; if(len>=K) return;
  L in2[W],f2[W]; for(int i=0;i<W;i++){f2[i]=forb[i]|adj[v][i];} f2[v>>6]|=1ULL<<(v&63);
  for(int i=0;i<W;i++){ L c=adj[v][i]&~in[i]&~forb[i]; while(c){int w=i*64+__builtin_ctzll(c); c&=c-1; memcpy(in2,in,sizeof in2); in2[w>>6]|=1ULL<<(w&63); dfs(w,in2,f2,len+1);} } }
int main(int argc,char**argv){ int m; while(scanf("%d %d",&n,&m)==2){ memset(adj,0,sizeof adj); memset(deg,0,sizeof deg);
    for(int e=0;e<m;e++){int a,b; scanf("%d %d",&a,&b); adj[a][b>>6]|=1ULL<<(b&63); adj[b][a>>6]|=1ULL<<(a&63); deg[a]++;deg[b]++;}
    double ad=2.0*m/n; K=(int)(ad+2)+1; memset(N,0,sizeof N); memset(S,0,sizeof S);
    for(int v=0;v<n;v++){ L in[W]={0},f[W]={0}; in[v>>6]|=1ULL<<(v&63); dfs(v,in,f,1);}
    int k1=1; while(k1<=K && N[k1]>0 && S[k1] > (k1-2)*N[k1]+1e-9) k1++; if(k1>K||N[k1]==0) k1--;
    printf("n %d m %d ad %.3f k1 %d slack %.3f   A_k:",n,m,ad,k1,k1-ad-2); for(int k=1;k<=K;k++) printf(" %.2f",N[k]>0?S[k]/N[k]:0); printf("\n"); fflush(stdout);} }
