// Labelled reveal game. Claim: G C4-free (triangle-free if TF), min degree >= DEG, dist(q0,qD) = D
// ==> induced path on TARGET vertices, GIVEN the lemma "two vertices at distance >= WINDIST give the target"
// (WINDIST=0 disables). Every revealed vertex x carries true distances a[x]=d(q0,x), b[x]=d(qD,x).
// Prover moves: (1) x with revealed degree < DEG: reveal a new neighbour; (2) x with a[x]>0 and no revealed
// neighbour at a-level a[x]-1: reveal that parent; (3) same for b. Adversary picks the new vertex's revealed
// neighbourhood S (C4-free, TF) and labels consistent with |label difference| <= 1 on edges, triangle
// inequality with q0,qD. Prover wins on an induced TARGET-path, or a vertex with a>=WINDIST or b>=WINDIST.
#define MAXN 32
#include "nauty.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint32_t u32;
static int ENDTF=0; static int DEG,D,TARGET,MAXD,TF,WINDIST;
static long nodes=0;
typedef struct { int k; u32 adj[MAXN]; signed char a[MAXN],b[MAXN]; } St;
static int ext(const u32*adj,int last,int len,u32 blocked){
  if(len>=TARGET)return 1;
  u32 m=adj[last]&~blocked, nb=blocked|adj[last];
  while(m){int w=__builtin_ctz(m); m&=m-1; if(ext(adj,w,len+1,nb|(1u<<w)))return 1;}
  return 0;
}
static int bestlen;
static void ext2(const u32*adj,int last,int len,u32 blocked){
  if(len>bestlen)bestlen=len;
  u32 m=adj[last]&~blocked, nb=blocked|adj[last];
  while(m){int w=__builtin_ctz(m); m&=m-1; ext2(adj,w,len+1,nb|(1u<<w));}
}
static int lip_end(const St*s,int x){ bestlen=0; ext2(s->adj,x,1,1u<<x); return bestlen; }
static int has_ip(const St*s){ for(int v=0;v<s->k;v++) if(ext(s->adj,v,1,1u<<v))return 1; return 0;}
#define HB 25
typedef struct {uint64_t h1,h2; signed char win_d, lose_d;} ent;
static ent *tab;
static void canon(const St*s,uint64_t*h1,uint64_t*h2){
  int k=s->k; graph g[MAXN],cg[MAXN]; int lab[MAXN],ptn[MAXN],orbits[MAXN];
  static DEFAULTOPTIONS_GRAPH(opt); opt.getcanon=TRUE; opt.defaultptn=FALSE; statsblk st;
  for(int i=0;i<k;i++){ g[i]=0; for(int j=0;j<k;j++) if(s->adj[i]>>j&1) g[i]|=bit[j]; }
  int p=0; uint64_t a=1469598103934665603ULL^k, b=0x9e3779b97f4a7c15ULL*k;
  for(int key=0;key<100;key++){ int any=0;
    for(int i=0;i<k;i++) if(s->a[i]*10+s->b[i]==key){lab[p]=i;ptn[p++]=1;any=1;}
    if(any){ptn[p-1]=0; a=(a^(key*7919+p))*1099511628211ULL;} }
  densenauty(g,lab,ptn,orbits,&opt,&st,1,k,cg);
  for(int i=0;i<k;i++){ a=(a^cg[i])*1099511628211ULL; b=(b+cg[i]+0x9e37)*0xbf58476d1ce4e5b9ULL; b^=b>>31;}
  *h1=a;*h2=b;
}
static int win(const St*s,int depth);
// move: reveal new neighbour of x; ra/rb = required label (-1 = free)
static int rec(const St*s,int depth,int x,int ra,int rb,const int*others,int no,int i,u32 Sm){
  if(i==no){
    if(ENDTF && (Sm&1)){ u32 tri=Sm&s->adj[0]; if(ENDTF==4) tri&=~2u; if(tri) return 1; }
    // choose labels
    int lo_a=0,hi_a=99,lo_b=0,hi_b=99;
    for(u32 m=Sm;m;m&=m-1){int t=__builtin_ctz(m); if(s->a[t]-1>lo_a)lo_a=s->a[t]-1; if(s->a[t]+1<hi_a)hi_a=s->a[t]+1; if(s->b[t]-1>lo_b)lo_b=s->b[t]-1; if(s->b[t]+1<hi_b)hi_b=s->b[t]+1;}
    if(lo_a<1)lo_a=1; if(lo_b<1)lo_b=1; // new vertex is not q0 / qD
    for(int A=lo_a;A<=hi_a;A++) for(int B=lo_b;B<=hi_b;B++){
      if(ra>=0&&A!=ra) continue; if(rb>=0&&B!=rb) continue;
      if(A+B<D || A-B>D || B-A>D) continue;
      if(WINDIST && (A>=WINDIST||B>=WINDIST)) continue; // prover wins there
      St t=*s; int k=s->k; t.k=k+1; t.adj[k]=Sm; t.a[k]=A; t.b[k]=B;
      for(int u=0;u<k;u++) if(Sm>>u&1) t.adj[u]|=1u<<k;
      if(!win(&t,depth-1)) return 0;
    }
    return 1;
  }
  if(!rec(s,depth,x,ra,rb,others,no,i+1,Sm)) return 0;
  int u=others[i];
  for(u32 m=Sm;m;m&=m-1){int t=__builtin_ctz(m); if((s->adj[u]&s->adj[t]) || (TF&&(s->adj[u]>>t&1))) return 1;}
  return rec(s,depth,x,ra,rb,others,no,i+1,Sm|(1u<<u));
}
static int addAND(const St*s,u32 must,int ra,int rb,int depth,int chainv);
static int rec2(const St*s,int depth,u32 must,int ra,int rb,int chainv,const int*others,int no,int i,u32 Sm){
  if(i==no){
    int lo_a=0,hi_a=99,lo_b=0,hi_b=99;
    for(u32 m=Sm;m;m&=m-1){int t=__builtin_ctz(m); if(s->a[t]-1>lo_a)lo_a=s->a[t]-1; if(s->a[t]+1<hi_a)hi_a=s->a[t]+1; if(s->b[t]-1>lo_b)lo_b=s->b[t]-1; if(s->b[t]+1<hi_b)hi_b=s->b[t]+1;}
    if(lo_a<1)lo_a=1; if(lo_b<1)lo_b=1;
    for(int A=lo_a;A<=hi_a;A++) for(int B=lo_b;B<=hi_b;B++){
      if(ra>=0&&A!=ra) continue; if(rb>=0&&B!=rb) continue;
      if(A+B<D || A-B>D || B-A>D) continue;
      if(WINDIST && (A>=WINDIST||B>=WINDIST)) continue;
      St t=*s; int k=s->k; t.k=k+1; t.adj[k]=Sm; t.a[k]=A; t.b[k]=B;
      for(int u=0;u<k;u++) if(Sm>>u&1) t.adj[u]|=1u<<k;
      int r;
      if(chainv>=0){ if(depth<2||t.k>=MAXN-1) return 0; r=addAND(&t,(1u<<chainv)|(1u<<k),-1,-1,depth-1,-1); }
      else r=win(&t,depth-1);
      if(!r) return 0;
    }
    return 1;
  }
  if(!rec2(s,depth,must,ra,rb,chainv,others,no,i+1,Sm)) return 0;
  int u=others[i];
  for(u32 m=Sm;m;m&=m-1){int t=__builtin_ctz(m); if((s->adj[u]&s->adj[t]) || (TF&&(s->adj[u]>>t&1))) return 1;}
  return rec2(s,depth,must,ra,rb,chainv,others,no,i+1,Sm|(1u<<u));
}
static int addAND(const St*s,u32 must,int ra,int rb,int depth,int chainv){
  if(depth<1) return 0;
  for(u32 m=must;m;m&=m-1){int a=__builtin_ctz(m); for(u32 m2=m&(m-1);m2;m2&=m2-1){int b=__builtin_ctz(m2); if(s->adj[a]&s->adj[b]) return 1; /* impossible -> vacuous */ }}
  int others[MAXN],no=0;
  for(int u=0;u<s->k;u++){ if(must>>u&1) continue; int ok=1; for(u32 m=must;m;m&=m-1){int t=__builtin_ctz(m); if((s->adj[u]&s->adj[t])||(TF&&(s->adj[u]>>t&1))){ok=0;break;}} if(ok) others[no++]=u; }
  return rec2(s,depth,must,ra,rb,chainv,others,no,0,must);
}
// RULE: endpoint e (0 or D) has, for each revealed nbr z with other-label D-1, a triangle avoiding z.
static int RULE=0;
static int tri_avoid(const St*s,int e,int z){ // revealed triangle e,y,y' with y,y' != z ?
  for(u32 m=s->adj[e]&~(1u<<z);m;m&=m-1){int y=__builtin_ctz(m); if(s->adj[y]&s->adj[e]&~(1u<<z)) return 1;} return 0; }
static int rule_move(const St*s,int depth,int e,int z){
  // (a) existing y
  for(u32 m=s->adj[e]&~(1u<<z);m;m&=m-1){int y=__builtin_ctz(m); if(s->adj[y]&s->adj[e]) continue;
    if(!addAND(s,(1u<<e)|(1u<<y),-1,-1,depth,-1)) return 0; }
  // (b) new w then new t
  return addAND(s,1u<<e,-1,-1,depth,e);
}
static int move(const St*s,int depth,int x,int ra,int rb){
  int others[MAXN],no=0;
  for(int u=0;u<s->k;u++) if(u!=x && !(s->adj[u]&s->adj[x]) && !(TF && (s->adj[u]>>x&1))) others[no++]=u;
  return rec(s,depth,x,ra,rb,others,no,0,1u<<x);
}
static int win(const St*s,int depth){
  nodes++;
  if(has_ip(s)) return 1;
  if(depth==0) return 0;
  if(s->k>=MAXN-1) return 0;
  uint64_t h1,h2; canon(s,&h1,&h2);
  ent*e=&tab[h1&((1u<<HB)-1)];
  if(e->h1==h1&&e->h2==h2){ if(e->win_d<=depth) return 1; if(e->lose_d>=depth) return 0; }
  int r=0;
  // move ordering: vertices that end long induced paths first
  int ord[MAXN],sc[MAXN];
  for(int x=0;x<s->k;x++){ sc[x]=lip_end(s,x); ord[x]=x; }
  for(int i=1;i<s->k;i++){int t=ord[i],j=i; while(j>0&&sc[ord[j-1]]<sc[t]){ord[j]=ord[j-1];j--;} ord[j]=t;}
  for(int oi=0;oi<s->k && !r;oi++){ int x=ord[oi];
    int hasA=(s->a[x]==0), hasB=(s->b[x]==0);
    for(u32 m=s->adj[x];m;m&=m-1){int t=__builtin_ctz(m); if(s->a[t]==s->a[x]-1)hasA=1; if(s->b[t]==s->b[x]-1)hasB=1;}
    if(!hasA && move(s,depth,x,s->a[x]-1,-1)) r=1;
    else if(!hasB && move(s,depth,x,-1,s->b[x]-1)) r=1;
    else if(__builtin_popcount(s->adj[x])<DEG && move(s,depth,x,-1,-1)) r=1;
  }
  if(RULE) for(int e=0;e<=D && !r;e+=D){
    for(u32 m=s->adj[e];m && !r;m&=m-1){int z=__builtin_ctz(m);
      int lab = (e==0)? s->b[z] : s->a[z];
      if(lab==D-1 && !tri_avoid(s,e,z) && rule_move(s,depth,e,z)) r=1; }
  }
  if(!(e->h1==h1&&e->h2==h2)){e->h1=h1;e->h2=h2;e->win_d=127;e->lose_d=-1;}
  if(r){ if(depth<e->win_d)e->win_d=depth;} else { if(depth>e->lose_d)e->lose_d=depth;}
  return r;
}
int main(int argc,char**argv){
  DEG=atoi(argv[1]);D=atoi(argv[2]);TARGET=atoi(argv[3]);MAXD=atoi(argv[4]);TF=atoi(argv[5]);WINDIST=atoi(argv[6]);
  nauty_check(WORDSIZE,1,MAXN,NAUTYVERSIONID);
  tab=calloc(1u<<HB,sizeof(ent));
  St s; memset(&s,0,sizeof s); s.k=D+1;
  for(int i=0;i<=D;i++){s.a[i]=i;s.b[i]=D-i; if(i<D){s.adj[i]|=1u<<(i+1);s.adj[i+1]|=1u<<i;}}
  int MIND=argc>7?atoi(argv[7]):1; if(getenv("ENDTF"))ENDTF=atoi(getenv("ENDTF")); if(getenv("RULE"))RULE=atoi(getenv("RULE"));
  for(int d=MIND;d<=MAXD;d++){ int r=win(&s,d); printf("depth %d %s nodes %ld\n",d,r?"WIN":"no",nodes); fflush(stdout); if(r)break; }
}
