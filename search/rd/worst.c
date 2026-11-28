// exact worst-case maximal extension (one- or two-ended) from geodesics of a few random diametral pairs; n<=64
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long U; int n; U adj[64]; int D[64][64]; int worst; long long nodes; long long LIM;
static inline U nbm(U m){U r=0; while(m){int b=__builtin_ctzll(m);m&=m-1;r|=adj[b];} return r;}
int two;
void ext(int a,int b,U P,int len){ if(++nodes>LIM) return; U ca=two?(adj[a]&~P&~nbm(P&~(1ULL<<a))):0; U cb=adj[b]&~P&~nbm(P&~(1ULL<<b));
  if(!ca&&!cb){ if(len<worst)worst=len; return;}
  while(ca){int w=__builtin_ctzll(ca);ca&=ca-1; ext(w,b,P|(1ULL<<w),len+1);}
  while(cb){int w=__builtin_ctzll(cb);cb&=cb-1; ext(a,w,P|(1ULL<<w),len+1);} }
int main(int argc,char**argv){ two=atoi(argv[1]); int pairs=atoi(argv[2]); LIM=atoll(argv[3]); srand(7); int m; if(scanf("%d %d",&n,&m)!=2) return 1;
  for(int i=0;i<m;i++){int a,b;if(scanf("%d %d",&a,&b)!=2)return 1; adj[a]|=1ULL<<b; adj[b]|=1ULL<<a;}
  int dm=0,dl=99; for(int s=0;s<n;s++){ for(int i=0;i<n;i++)D[s][i]=-1; int q[64],h=0,t=0; D[s][s]=0;q[t++]=s; while(h<t){int x=q[h++]; U c=adj[x]; while(c){int y=__builtin_ctzll(c);c&=c-1; if(D[s][y]<0){D[s][y]=D[s][x]+1;q[t++]=y;}}} for(int i=0;i<n;i++) if(D[s][i]>dm)dm=D[s][i]; int dg=__builtin_popcountll(adj[s]); if(dg<dl)dl=dg; }
  int ms=99; int full=1;
  for(int pi=0;pi<pairs;pi++){ int x,y; do{x=rand()%n;y=rand()%n;}while(D[x][y]!=dm);
    int g[64],L=0,v=x; g[L++]=v; while(v!=y){ U c=adj[v]; int bb[64],k=0; while(c){int w=__builtin_ctzll(c);c&=c-1; if(D[w][y]==D[v][y]-1) bb[k++]=w;} v=bb[rand()%k]; g[L++]=v;}
    U P=0; for(int i=0;i<L;i++)P|=1ULL<<g[i]; worst=99; nodes=0; ext(x,y,P,L); if(nodes>LIM) full=0; int sl=worst-(dm+dl); if(sl<ms)ms=sl; }
  printf("n %d delta %d diam %d two %d worst-slack vs D+delta %d (complete=%d)  proven one-end bound slack %d\n",n,dl,dm,two,ms,full,(dl+1)/2-dl); }
