// Search for graphs in class C_k: girth >= 5, min degree >= ceil(k/2), no induced P_{k+2}, a vertex of degree >= k.
// Random greedy girth-5 graphs (with a few forced hubs); compute L = longest induced path; report (n, delta, Delta, L).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 128
int n, adj[MAXN][MAXN], deg[MAXN], nb[MAXN][MAXN];
int dist3(int a,int b){ // is dist(a,b) <= 3 ?
  if(a==b||adj[a][b])return 1;
  for(int i=0;i<deg[a];i++){int x=nb[a][i]; if(adj[x][b])return 1;
    for(int j=0;j<deg[x];j++){int y=nb[x][j]; if(adj[y][b])return 1;}}
  return 0;}
void addE(int a,int b){adj[a][b]=adj[b][a]=1;nb[a][deg[a]++]=b;nb[b][deg[b]++]=a;}
int best, onp[MAXN], blk[MAXN], cap;
void dfs(int v,int len){ // path ends at v; blk[x] = number of path vertices adjacent to x (excluding v's role handled)
  if(len>best)best=len; if(best>=cap)return;
  for(int i=0;i<deg[v];i++){int y=nb[v][i]; if(onp[y]||blk[y]>1)continue; // y adjacent only to v on path
    onp[y]=1; for(int j=0;j<deg[y];j++)blk[nb[y][j]]++;
    dfs(y,len+1);
    for(int j=0;j<deg[y];j++)blk[nb[y][j]]--; onp[y]=0; if(best>=cap)return;}
}
int longest(int c){best=0;cap=c;for(int s=0;s<n;s++){memset(onp,0,sizeof onp);memset(blk,0,sizeof blk);
  onp[s]=1;for(int j=0;j<deg[s];j++)blk[nb[s][j]]++; dfs(s,1); if(best>=cap)break;}return best;}
int main(int argc,char**argv){
  int seed=atoi(argv[1]), iters=atoi(argv[2]);
  srand(seed);
  for(int it=0;it<iters;it++){
    n=20+rand()%60; memset(adj,0,sizeof adj); memset(deg,0,sizeof deg);
    int dmin=4+rand()%3, hubs=1+rand()%3, hdeg=dmin+3+rand()%6;
    for(int t=0;t<200000;t++){
      int a=rand()%n,b=rand()%n;
      int ta=(a<hubs)?hdeg:dmin, tb=(b<hubs)?hdeg:dmin;
      if(deg[a]>=ta+ (rand()%4==0) || deg[b]>=tb+(rand()%4==0))continue;
      if(dist3(a,b))continue; addE(a,b);}
    int d=99,D=0; for(int v=0;v<n;v++){if(deg[v]<d)d=deg[v]; if(deg[v]>D)D=deg[v];}
    if(d<4)continue;
    int kmax = (2*d<D)?2*d:D;          // need k <= 2 delta and k <= Delta
    int L=longest(kmax+2);            // need L <= k+1, i.e. L <= kmax+1
    if(argc>3) printf("n=%d d=%d D=%d kmax=%d L>=%d\n",n,d,D,kmax,L);
    if(L<=kmax+1){ int k=(L-1>(d*2-1)?L-1:L-1); if(k<1)k=1;
      printf("FOUND n=%d delta=%d Delta=%d L=%d -> in C_k for k in [%d,%d]\n",n,d,D,L,L-1,kmax);
      printf("G"); for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(adj[a][b])printf(" %d-%d",a,b); printf("\n"); fflush(stdout);}
  }
  return 0;}
