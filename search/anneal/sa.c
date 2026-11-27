// Simulated annealing: C4-free graphs with longest induced path <= PMAX, maximize sum_v alpha(N(v)) - 3n.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long U;
int n, PMAX, RMIN=0; U adj[64];
int best,CAP;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; if(best>=CAP)return; U c=adj[v]&~inpath&~forb;
  while(c){int w=__builtin_ctzll(c); c&=c-1; dfs(w,inpath|(1ULL<<w),forb|adj[v]|(1ULL<<v),len+1); if(best>=CAP)return;} }
int pathok(){ CAP=PMAX+1; best=0; for(int v=0;v<n;v++){ dfs(v,1ULL<<v,0,1); if(best>PMAX) return 0;} return 1; }
int pathlen(){ CAP=PMAX+4; best=0; for(int v=0;v<n;v++){ dfs(v,1ULL<<v,0,1); if(best>=CAP) break;} return best; }
int c4at(int u,int v){ // would edge uv (present) be in a C4? exists a~u, b~v, a~b, a!=v, b!=u, a!=b
  U A=adj[u]&~(1ULL<<v); U B=adj[v]&~(1ULL<<u);
  while(A){int a=__builtin_ctzll(A); A&=A-1; if(adj[a]&B&~(1ULL<<a)) return 1;}
  // also C4 u-x-v-y-u with u,v nonadjacent handled elsewhere; here also need: common neighbours of u,v >=2 is a C4 u x v y
  if(__builtin_popcountll(adj[u]&adj[v])>=2) return 1;
  return 0; }
int score(){ int s=0; for(int v=0;v<n;v++){ int d=__builtin_popcountll(adj[v]); int t=0; U m=adj[v]; while(m){int u=__builtin_ctzll(m); m&=m-1; t+=__builtin_popcountll(adj[u]&adj[v]);} s+=d-t/2; } return s-3*n; }
int conn_rad(){ int r=99; for(int s0=0;s0<n;s0++){ U seen=1ULL<<s0,fr=seen; int d=0; while(1){U nf=0,m=fr; while(m){int b=__builtin_ctzll(m);m&=m-1;nf|=adj[b];} nf&=~seen; if(!nf)break; seen|=nf; fr=nf; d++;} if(seen!=((n==64)?~0ULL:((1ULL<<n)-1))) return -1; if(d<r)r=d;} return r; }
void pr(){ printf("%d:",n); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(adj[i]>>j&1) printf(" %d-%d",i,j); printf("\n"); }
int main(int argc,char**argv){ n=atoi(argv[1]); PMAX=atoi(argv[2]); long iters=atol(argv[3]); srand(atoi(argv[4])); if(getenv("RMIN")) RMIN=atoi(getenv("RMIN"));
  memset(adj,0,sizeof adj);
  if(argc>5){ int a,b; while(scanf("%d %d",&a,&b)==2){adj[a]|=1ULL<<b; adj[b]|=1ULL<<a;} printf("init score %d pathok %d best %d\n",score(),pathok(),best); }
  int cur=10*score(), bestsc=-1000;
  double T=2.0;
  for(long it=0;it<iters;it++){
    T=20.0*(1-(double)it/iters)+0.5;
    int u=rand()%n, v=rand()%n; if(u==v) continue;
    adj[u]^=1ULL<<v; adj[v]^=1ULL<<u;
    int ok=1;
    if(adj[u]>>v&1){ if(c4at(u,v)) ok=0; }
    int pl=0;
    if(ok){ pl=pathlen(); int pen=pl>PMAX?pl-PMAX:0; if(RMIN){ int r=conn_rad(); if(r<0) pen+=2; else if(r<RMIN) pen+=RMIN-r; } int ns=10*score()-25*pen; if(ns>=cur || exp((ns-cur)/T) > (double)rand()/RAND_MAX){ cur=ns; if(pl<=PMAX && (!RMIN || conn_rad()>=RMIN) && ns/10>bestsc){bestsc=ns/10; if(bestsc>-3){ int r=conn_rad(); printf("it %ld score %d rad %d path<=%d ",it,cur,r,PMAX); pr(); fflush(stdout);} } continue; } }
    adj[u]^=1ULL<<v; adj[v]^=1ULL<<u;
  }
  printf("final best %d\n",bestsc);
}
