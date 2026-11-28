// C version of game.py with nauty canonical memo. Args: DEG DIST TARGET MAXD TF
// Sound for: connected? (not needed) graph G, C4-free (and triangle-free if TF), min degree >= DEG,
// dist(q0,qDIST) >= DIST  =>  induced path on TARGET vertices.  Prover win = proof.
#define MAXN 32
#include "nauty.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint32_t u32;
static int DEG,DIST,TARGET,MAXD,TF;
static long nodes=0;
static int ext(u32*adj,int last,int len,u32 blocked){
  if(len>=TARGET)return 1;
  u32 m=adj[last]&~blocked, nb=blocked|adj[last];
  while(m){int w=__builtin_ctz(m); m&=m-1; if(ext(adj,w,len+1,nb|(1u<<w)))return 1;}
  return 0;
}
static int has_ip(u32*adj,int k){ for(int s=0;s<k;s++) if(ext(adj,s,1,1u<<s))return 1; return 0;}
static int dist(u32*adj,int a,int b){u32 seen=1u<<a,fr=seen;int d=0; while(fr){ if(fr>>b&1)return d; u32 nf=0; for(u32 m=fr;m;m&=m-1)nf|=adj[__builtin_ctz(m)]; nf&=~seen; seen|=nf; fr=nf; d++;} return 99;}
// memo
#define HB 24
typedef struct {uint64_t h1,h2; signed char win_d, lose_d;} ent; // win_d: min depth proven win (127 none); lose_d: max depth proven lose (-1 none)
static ent *tab;
static void canon(u32*adj,int k,uint64_t*h1,uint64_t*h2){
  graph g[MAXN],cg[MAXN]; int lab[MAXN],ptn[MAXN],orbits[MAXN];
  static DEFAULTOPTIONS_GRAPH(opt); opt.getcanon=TRUE; opt.defaultptn=FALSE; statsblk st;
  for(int i=0;i<k;i++){ g[i]=0; for(int j=0;j<k;j++) if(adj[i]>>j&1) g[i]|=bit[j]; }
  int p=0; lab[p]=0;ptn[p++]=1; lab[p]=DIST;ptn[p++]=0;
  for(int i=0;i<k;i++) if(i!=0&&i!=DIST){lab[p]=i;ptn[p++]=1;} ptn[p-1]=0;
  densenauty(g,lab,ptn,orbits,&opt,&st,1,k,cg);
  uint64_t a=1469598103934665603ULL^k, b=0x9e3779b97f4a7c15ULL*k;
  for(int i=0;i<k;i++){ a=(a^cg[i])*1099511628211ULL; b=(b+cg[i]+0x9e37)*0xbf58476d1ce4e5b9ULL; b^=b>>31;}
  *h1=a;*h2=b;
}
static int win(u32*adj,int k,int depth);
static int all_ok(u32*adj,int k,int v,int depth){
  int others[MAXN],no=0;
  for(int u=0;u<k;u++) if(u!=v && !(adj[u]&adj[v]) && !(TF && (adj[u]>>v&1))) others[no++]=u;
  // enumerate subsets S of others, pairwise compatible
  int stack[MAXN]; u32 S=1u<<v;
  // iterative DFS over include/exclude
  int idx[MAXN]; int sz=0; // chosen indices
  // recursive lambda substitute
  int rec(int i,u32 Sm){
    if(i==no){
      u32 nadj[MAXN]; memcpy(nadj,adj,4*k); nadj[k]=Sm;
      for(int u=0;u<k;u++) if(Sm>>u&1) nadj[u]|=1u<<k;
      if(dist(nadj,0,DIST)<DIST) return 1;
      return win(nadj,k+1,depth-1);
    }
    if(!rec(i+1,Sm)) return 0;
    int u=others[i]; int ok=1;
    for(u32 m=Sm;m;m&=m-1){int s=__builtin_ctz(m); if((adj[u]&adj[s]) || (TF&&(adj[u]>>s&1))){ok=0;break;}}
    if(ok) return rec(i+1,Sm|(1u<<u));
    return 1;
  }
  (void)stack;(void)idx;(void)sz;(void)S;
  return rec(0,1u<<v);
}
static int win(u32*adj,int k,int depth){
  nodes++;
  if(has_ip(adj,k)) return 1;
  if(depth==0) return 0;
  if(k>=MAXN-1) return 0;
  uint64_t h1,h2; canon(adj,k,&h1,&h2);
  ent*e=&tab[h1&((1u<<HB)-1)];
  if(e->h1==h1&&e->h2==h2){ if(e->win_d<=depth) return 1; if(e->lose_d>=depth) return 0; }
  int r=0;
  for(int v=0;v<k && !r;v++) if(__builtin_popcount(adj[v])<DEG && all_ok(adj,k,v,depth)) r=1;
  if(!(e->h1==h1&&e->h2==h2)){e->h1=h1;e->h2=h2;e->win_d=127;e->lose_d=-1;}
  if(r){ if(depth<e->win_d)e->win_d=depth;} else { if(depth>e->lose_d)e->lose_d=depth;}
  return r;
}
int main(int argc,char**argv){
  DEG=atoi(argv[1]);DIST=atoi(argv[2]);TARGET=atoi(argv[3]);MAXD=atoi(argv[4]);TF=argc>5?atoi(argv[5]):0;
  nauty_check(WORDSIZE,1,MAXN,NAUTYVERSIONID);
  tab=calloc(1u<<HB,sizeof(ent));
  u32 adj[MAXN]={0}; int k=DIST+1;
  for(int i=0;i<DIST;i++){adj[i]|=1u<<(i+1);adj[i+1]|=1u<<i;}
  for(int d=1;d<=MAXD;d++){ int r=win(adj,k,d); printf("depth %d %s nodes %ld\n",d,r?"WIN":"no",nodes); fflush(stdout); if(r)break; }
}
