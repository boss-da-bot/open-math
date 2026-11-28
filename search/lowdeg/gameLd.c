// gameL: gameZc with far moves restricted to z in U or N(U) (FARU=1) and tried first (FARFIRST=1).
// gameZc: gameH4c extended with z-as-centre far moves (see far_move). Derived from gameH6c.
// gameH4c extended with dynamic centres ("far move", rad >= 4 used at vertices near v).
// A far move at a revealed vertex z (label to v <= FARD, z not used before) adds a centre y with
// d(z, y) = f in {4,5,6}: y is a new vertex (adjacent only to revealed vertices at revealed-graph distance
// >= f-1 from z) or an existing vertex at revealed-graph distance >= f from z. Labels of old vertices to the
// new centre are unknown (255) except z (= f), y (= 0) and the neighbours of y (= 1). Moves that need a
// neighbour's label (parent, a2) are only offered when all revealed neighbours have that label known.
// Input: dump_init.py lines (4 initial centres). argv: A B maxdepth [log2 table] ; env FAR=0 disables far.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXV 22
#define KM 7
#define UNK 255
typedef struct { int k, nc; int8_t cen[KM], cap[KM]; uint32_t used; uint32_t adj[MAXV]; uint8_t lab[MAXV][KM]; } St;
static int NCIN=4; static int DEGCAP=0; // DEGCAP=1: HYPOTHESIS (unproven) deg(u)<=4 for u in U, deg<=3 for N(U)\{v}
 static int NU, FAR=1, FARD=2, FARU=1, FARFIRST=1; static long nodes;
static int iprec(const St*s,int last,int len,uint32_t bl){ if(len>=8) return 1; uint32_t m=s->adj[last]&~bl, nb=bl|s->adj[last];
  while(m){int w=__builtin_ctz(m); m&=m-1; if(iprec(s,w,len+1,nb|(1u<<w))) return 1;} return 0; }
static int has_ip(const St*s){ for(int v=0;v<s->k;v++) if(iprec(s,v,1,1u<<v)) return 1; return 0; }
static int best_; static void lrec(const St*s,int last,int len,uint32_t bl){ if(len>best_)best_=len; uint32_t m=s->adj[last]&~bl, nb=bl|s->adj[last];
  while(m){int w=__builtin_ctz(m); m&=m-1; lrec(s,w,len+1,nb|(1u<<w));} }
typedef struct { uint8_t used; int8_t wd, ld; St s; } Ent;
static Ent*T; static uint64_t TS;
static int same(const St*a,const St*b){ if(a->k!=b->k||a->nc!=b->nc||a->used!=b->used) return 0; if(memcmp(a->cen,b->cen,KM)) return 0;
  if(memcmp(a->adj,b->adj,4*a->k)) return 0; return !memcmp(a->lab,b->lab,KM*a->k); }
static uint64_t hs(const St*s){ uint64_t h=1469598103934665603ULL^(s->k*31+s->nc)^((uint64_t)s->used<<20);
  for(int i=0;i<s->k;i++){ h=(h^s->adj[i])*1099511628211ULL; for(int j=0;j<s->nc;j++) h=(h^s->lab[i][j])*1099511628211ULL; } return h; }
static Ent*look(const St*s,int cr){ uint64_t h=hs(s)&(TS-1);
  for(int p=0;p<8;p++){ Ent*e=&T[(h+p)&(TS-1)]; if(!e->used){ if(!cr) return NULL; e->used=1; e->s=*s; e->wd=-1; e->ld=-1; return e; } if(same(&e->s,s)) return e; }
  if(!cr) return NULL; Ent*e=&T[h]; e->used=1; e->s=*s; e->wd=-1; e->ld=-1; return e; }
static int win(const St*s,int d);
static int nsets(const St*s,uint32_t must,uint32_t allowed,uint32_t*out){
  int k=s->k,cnt=0,M[MAXV],nm=0; for(int u=0;u<k;u++) if(must>>u&1) M[nm++]=u;
  for(int a=0;a<nm;a++)for(int b=a+1;b<nm;b++) if(s->adj[M[a]]&s->adj[M[b]]) return 0;
  int O[MAXV],no=0; for(int u=0;u<k;u++){ if(must>>u&1||!(allowed>>u&1)) continue; int ok=1; for(int a=0;a<nm;a++) if(s->adj[u]&s->adj[M[a]]){ok=0;break;} if(ok)O[no++]=u; }
  uint32_t SS[64]; int SI[64], sp=1; SS[0]=must; SI[0]=0;
  while(sp){ sp--; uint32_t S=SS[sp]; int i=SI[sp]; if(i==no){ out[cnt++]=S; continue; }
    SS[sp]=S; SI[sp]=i+1; sp++; int u=O[i],ok=1; uint32_t m=S&~must; while(m){int x=__builtin_ctz(m); m&=m-1; if(s->adj[u]&s->adj[x]){ok=0;break;}}
    if(ok){ SS[sp]=S|(1u<<u); SI[sp]=i+1; sp++; } }
  return cnt; }
static int cdk(const St*s,int i,int j){ return s->lab[(int)s->cen[j]][i]; } // may be UNK
static int addv(const St*s,uint32_t S,int fixi,int fixv,int d){ // AND over label vectors of a new vertex adjacent exactly to S
  if(DEGCAP){ uint32_t Um=0; for(int i=1;i<=NU;i++) Um|=1u<<i; uint32_t NUm=0; for(int i=1;i<=NU;i++) NUm|=s->adj[i]; NUm&=~1u;
    uint32_t m=S; while(m){ int t=__builtin_ctz(m); m&=m-1; int dg=__builtin_popcount(s->adj[t]);
      if((Um>>t&1) && dg>=4) return 1; if(!(Um>>t&1) && (NUm>>t&1) && dg>=3) return 1; } }
  int nc=s->nc, lo[KM],hi[KM];
  for(int i=0;i<nc;i++){ lo[i]=1; hi[i]=s->cap[i]; uint32_t m=S;
    while(m){int t=__builtin_ctz(m); m&=m-1; int l=s->lab[t][i]; if(l==UNK) continue; if(l-1>lo[i])lo[i]=l-1; if(l+1<hi[i])hi[i]=l+1;}
    if(i==fixi){ if(fixv<lo[i]||fixv>hi[i]) return 1; lo[i]=hi[i]=fixv; }
    if(S>>s->cen[i]&1){ if(hi[i]>1)hi[i]=1; } else if(lo[i]<2) lo[i]=2;
    if(lo[i]>hi[i]) return 1; }
  St c=*s; int k=s->k; c.k=k+1; c.adj[k]=S; for(int u=0;u<k;u++) if(S>>u&1) c.adj[u]|=1u<<k;
  int L[KM]; for(int i=0;i<nc;i++) L[i]=lo[i];
  for(;;){ int ok=1;
    for(int i=0;i<nc&&ok;i++)for(int j=i+1;j<nc;j++){ int dd=cdk(s,i,j); if(dd==UNK) continue; if(abs(L[i]-L[j])>dd||dd>L[i]+L[j]){ok=0;break;} }
    if(ok){ for(int i=0;i<nc;i++) c.lab[k][i]=L[i]; for(int i=nc;i<KM;i++) c.lab[k][i]=0; if(!win(&c,d-1)) return 0; }
    int i=0; while(i<nc && L[i]==hi[i]){ L[i]=lo[i]; i++; } if(i==nc) break; L[i]++; }
  return 1; }
static int and_add(const St*s,uint32_t must,int fixi,int fixv,int d){
  static uint32_t bufs[24][1<<15]; uint32_t*sets=bufs[d]; int ns=nsets(s,must,~0u,sets);
  for(int q=0;q<ns;q++) if(!addv(s,sets[q],fixi,fixv,d)) return 0; return 1; }
static void rdist(const St*s,int z,int*D){ for(int i=0;i<s->k;i++) D[i]=99; D[z]=0; int q[MAXV],h=0,t=0; q[t++]=z;
  while(h<t){int a=q[h++]; uint32_t m=s->adj[a]; while(m){int b=__builtin_ctz(m); m&=m-1; if(D[b]==99){D[b]=D[a]+1;q[t++]=b;}}} }
// z-as-centre far move: z becomes a centre; every old vertex gets its exact distance to z (all consistent
// choices enumerated); then, unless some old vertex already has distance >= 4 to z, a new vertex y with
// d(z, y) = 4 is added (exists since ecc(z) >= 4 and G is connected), with full labels as usual.
static int zlab_ok(const St*c,int w,int nc){ // check w's new label against labelled neighbours and centres
  int l=c->lab[w][nc];
  uint32_t m=c->adj[w]; while(m){int t=__builtin_ctz(m); m&=m-1; int lt=c->lab[t][nc]; if(lt!=UNK && abs(l-lt)>1) return 0;}
  for(int i=0;i<nc;i++){ int ci=c->cen[i]; int dzc=c->lab[ci][nc]; if(dzc==UNK) continue; // |d(z,w)-d(ci,w)| <= d(z,ci) <= sum
    int dw=c->lab[w][i]; if(abs(l-dw)>dzc || dzc>l+dw) return 0; }
  return 1; }
static int zrec(St*c,int*order,int pos,int z,int nc,int d){
  int k=c->k;
  if(pos==k){
    int has4=0; for(int u=0;u<k;u++) if(c->lab[u][nc]>=4) has4=1;
    if(has4) return win(c,d-1);
    static uint32_t bufs[24][1<<15]; uint32_t*sets=bufs[d]; int ns=nsets(c,0,~0u,sets);
    for(int q=0;q<ns;q++){ if(!addv(c,sets[q],nc,4,d)) return 0; } // S may be empty: y need not touch the revealed part
    return 1; }
  int w=order[pos];
  int lo=(w==z)?0:1, hi=(w==z)?0:6;
  if(w!=z){ if(c->adj[w]>>z&1){ lo=hi=1; } else lo=2; }
  for(int l=lo;l<=hi;l++){ c->lab[w][nc]=l; if(zlab_ok(c,w,nc)){ if(!zrec(c,order,pos+1,z,nc,d)) { c->lab[w][nc]=UNK; return 0; } } }
  c->lab[w][nc]=UNK; return 1; }
static int far_move(const St*s,int z,int d){
  int k=s->k, nc=s->nc; St c=*s; c.nc=nc+1; c.cen[nc]=z; c.cap[nc]=6; c.used|=1u<<z;
  for(int u=0;u<k;u++) c.lab[u][nc]=UNK;
  int D[MAXV]; rdist(s,z,D); int order[MAXV], o=0; // BFS order from z, then the rest
  for(int r=0;r<=99;r++) for(int u=0;u<k;u++) if(D[u]==r) order[o++]=u;
  return zrec(&c,order,0,z,nc,d); }
static int try_far(const St*s,int d){ int k=s->k; if(s->nc>=KM || k>=MAXV-1) return 0;
  uint32_t Um=0; for(int i=1;i<=NU;i++) Um|=1u<<i; uint32_t NUm=Um; for(int i=1;i<=NU;i++) NUm|=s->adj[i];
  for(int z=0;z<k;z++){ if(s->used>>z&1) continue; if(s->lab[z][0]==UNK||s->lab[z][0]>FARD) continue;
    if(FARU && !(NUm>>z&1)) continue; if(far_move(s,z,d)) return 1; }
  return 0; }
static int win(const St*s,int d){
  nodes++; if(has_ip(s)) return 1; if(d<=0) return 0;
  Ent*e=look(s,0); if(e){ if(e->wd>=0&&e->wd<=d) return 1; if(e->ld>=0&&e->ld>=d) return 0; }
  int k=s->k,sc[MAXV],ord[MAXV]; for(int v=0;v<k;v++){ best_=0; lrec(s,v,1,1u<<v); sc[v]=best_; ord[v]=v; }
  for(int a=0;a<k;a++)for(int b=a+1;b<k;b++) if(sc[ord[b]]>sc[ord[a]]){int t=ord[a];ord[a]=ord[b];ord[b]=t;}
  int res=0;
  if(FAR && FARFIRST) res=try_far(s,d);
  if(!res && k<MAXV-1) for(int oi=0;oi<k&&!res;oi++){ int x=ord[oi];
    for(int i=0;i<s->nc&&!res;i++){ if(s->cen[i]==x) continue; int dd=s->lab[x][i]; if(dd==UNK) continue;
      uint32_t m=s->adj[x]; int ok=0, unk=0; while(m){int t=__builtin_ctz(m); m&=m-1; if(s->lab[t][i]==UNK) unk=1; else if(s->lab[t][i]==dd-1) ok=1;}
      if(!ok && !unk && and_add(s,1u<<x,i,dd-1,d)) res=1; }
    if(!res && x>=1 && x<=NU){ uint32_t m=s->adj[x]; int ok=0,unk=0; while(m){int t=__builtin_ctz(m); m&=m-1; if(s->lab[t][0]==UNK) unk=1; else if(s->lab[t][0]==2) ok=1;}
      if(!ok && !unk && and_add(s,1u<<x,0,2,d)) res=1; } }
  if(!res && FAR && !FARFIRST) res=try_far(s,d);
  e=look(s,1); if(res){ if(e->wd<0||d<e->wd) e->wd=d; } else { if(d>e->ld) e->ld=d; }
  return res; }
int main(int argc,char**argv){
  int A=atoi(argv[1]),B=atoi(argv[2]),D=atoi(argv[3]); int lg=argc>4?atoi(argv[4]):21;
  if(getenv("FAR")) FAR=atoi(getenv("FAR")); if(getenv("FARD")) FARD=atoi(getenv("FARD")); if(getenv("DEGCAP")) DEGCAP=atoi(getenv("DEGCAP")); if(getenv("NC")) NCIN=atoi(getenv("NC")); if(getenv("FARU")) FARU=atoi(getenv("FARU")); if(getenv("FARFIRST")) FARFIRST=atoi(getenv("FARFIRST"));
  TS=1ULL<<lg; T=calloc(TS,sizeof(Ent));
  char line[4096]; long idx=-1,sol=0,uns=0;
  while(fgets(line,sizeof line,stdin)){ idx++; if(idx%B!=A) continue;
    char*p=line; St s; memset(&s,0,sizeof s); s.k=strtol(p,&p,10); NU=strtol(p,&p,10); s.nc=NCIN;
    for(int i=0;i<s.nc;i++) s.cen[i]=strtol(p,&p,10); for(int i=0;i<s.nc;i++) s.cap[i]=strtol(p,&p,10);
    for(int i=0;i<s.k;i++) s.adj[i]=strtol(p,&p,10);
    for(int i=0;i<s.k;i++) for(int j=0;j<s.nc;j++) s.lab[i][j]=strtol(p,&p,10);
    for(int i=0;i<s.nc;i++) s.used|=1u<<s.cen[i];
    int d,w=0; for(d=1;d<=D;d++) if(win(&s,d)){w=1;break;}
    if(w){sol++; printf("%ld WIN %d\n",idx,d);} else {uns++; printf("%ld OPEN\n",idx);} fflush(stdout);
    memset(T,0,TS*sizeof(Ent)); }
  fprintf(stderr,"shard %d/%d solved %ld unsolved %ld nodes %ld\n",A,B,sol,uns,nodes); return 0; }
