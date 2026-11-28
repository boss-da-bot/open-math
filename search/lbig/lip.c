// longest induced path (vertices), radius, l(G) for graphs given as edge lists.
// usage: lip [-t target] [-s startlist|all] [-T seconds] < graph   (format: n m, then m edges)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MAXN 1024
#define W ((MAXN+63)/64)
typedef unsigned long long u64;
int n, nw; u64 adj[MAXN][W]; int deg[MAXN]; int nb[MAXN][MAXN];
int best=0, target=1<<30; int bestpath[MAXN], cur[MAXN]; double tlimit=1e18; clock_t t0; long long nodes=0; int timed_out=0;
static inline int popc(u64*a){int c=0;for(int i=0;i<nw;i++)c+=__builtin_popcountll(a[i]);return c;}
// blocked: vertices that can no longer be used (in path or adjacent to a non-last path vertex)
void dfs(int len, int last, u64*blocked){
  nodes++;
  if(len>best){best=len;memcpy(bestpath,cur,sizeof(int)*len);}
  if(best>=target) return;
  if((nodes&0xfffff)==0 && (double)(clock()-t0)/CLOCKS_PER_SEC>tlimit){timed_out=1;}
  if(timed_out) return;
  // bound: len + reachable free vertices from last avoiding blocked (BFS)
  u64 nbl[W]; for(int i=0;i<nw;i++) nbl[i]=blocked[i]|adj[last][i];
  // free = not nbl ; candidate next = neighbours of last not blocked
  {
    u64 seen[W]; memset(seen,0,sizeof(u64)*nw); int q[MAXN],qh=0,qt=0,cnt=0;
    for(int k=0;k<deg[last];k++){int w=nb[last][k]; if(!((blocked[w>>6]>>(w&63))&1)){ if(!((seen[w>>6]>>(w&63))&1)){seen[w>>6]|=1ULL<<(w&63);q[qt++]=w;}}}
    while(qh<qt){int x=q[qh++];cnt++; for(int k=0;k<deg[x];k++){int y=nb[x][k]; if(((nbl[y>>6]>>(y&63))&1)) continue; if((seen[y>>6]>>(y&63))&1) continue; seen[y>>6]|=1ULL<<(y&63); q[qt++]=y;}}
    if(len+cnt<=best) return;
  }
  for(int k=0;k<deg[last];k++){int w=nb[last][k];
    if((blocked[w>>6]>>(w&63))&1) continue;
    u64 nbk[W]; for(int i=0;i<nw;i++) nbk[i]=blocked[i]|adj[last][i];
    nbk[w>>6]|=1ULL<<(w&63);
    cur[len]=w; dfs(len+1,w,nbk);
    if(best>=target||timed_out) return;
  }
}
int alphaN(int v){ // independence number of N(v), brute force via recursion on list
  int m=deg[v]; int *L=nb[v];
  // simple branch and bound
  int bestA=0; int stackSel[64];
  // recursive lambda via explicit function
  int rec(int i,int sz,int*chosen){
    if(sz+(m-i)<=bestA) return 0;
    if(i==m){ if(sz>bestA) bestA=sz; return 0;}
    int ok=1; for(int j=0;j<sz;j++) if((adj[L[i]][chosen[j]>>6]>>(chosen[j]&63))&1){ok=0;break;}
    if(ok){chosen[sz]=L[i]; rec(i+1,sz+1,chosen);} rec(i+1,sz,chosen); return 0;}
  rec(0,0,stackSel); return bestA;
}
int main(int argc,char**argv){
  int startall=1, start0=0;
  for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-t")) target=atoi(argv[++i]); else if(!strcmp(argv[i],"-v0")) {startall=0;} else if(!strcmp(argv[i],"-T")) tlimit=atof(argv[++i]); }
  int m; if(scanf("%d %d",&n,&m)!=2) return 1; nw=(n+63)/64;
  for(int i=0;i<m;i++){int a,b;scanf("%d %d",&a,&b); if(a==b) continue; if((adj[a][b>>6]>>(b&63))&1) continue; adj[a][b>>6]|=1ULL<<(b&63); adj[b][a>>6]|=1ULL<<(a&63); nb[a][deg[a]++]=b; nb[b][deg[b]++]=a;}
  // radius via BFS
  int rad=1<<30, diam=0, mindeg=1<<30, maxdeg=0; double lsum=0;
  for(int s=0;s<n;s++){ int d[MAXN]; for(int i=0;i<n;i++) d[i]=-1; int q[MAXN],h=0,t=0; d[s]=0;q[t++]=s; while(h<t){int x=q[h++]; for(int k=0;k<deg[x];k++){int y=nb[x][k]; if(d[y]<0){d[y]=d[x]+1;q[t++]=y;}}}
    int e=0; for(int i=0;i<n;i++){ if(d[i]<0){printf("disconnected\n");return 0;} if(d[i]>e)e=d[i];} if(e<rad)rad=e; if(e>diam)diam=e;
    if(deg[s]<mindeg)mindeg=deg[s]; if(deg[s]>maxdeg)maxdeg=deg[s]; lsum+=alphaN(s);}
  // C4 check
  int c4=0; for(int a=0;a<n&&!c4;a++) for(int b=a+1;b<n&&!c4;b++){int c=0; for(int i=0;i<nw;i++) c+=__builtin_popcountll(adj[a][i]&adj[b][i]); if(c>=2) c4=1;}
  double l=lsum/n;
  t0=clock();
  int ns = startall? n : 1;
  for(int s=0;s<ns;s++){ u64 bl[W]; memset(bl,0,sizeof(bl)); bl[s>>6]|=1ULL<<(s&63); cur[0]=s; dfs(1,s,bl); if(best>=target||timed_out) break; }
  printf("n %d m %d rad %d diam %d mindeg %d maxdeg %d c4 %d l %.4f path %d%s rad+l %.3f slack %.3f nodes %lld\n", n, m, rad, diam, mindeg, maxdeg, c4, l, best, timed_out?"(timeout,lower bound)":(best>=target?"(>=target)":""), rad+l, best-rad-l, nodes);
  printf("pathverts"); for(int i=0;i<best;i++) printf(" %d",bestpath[i]); printf("\n");
  return 0;
}
