// C port of gameH4.py (lemma K_4 reveal game, 4 centres). Reads initial states (dump_init.py format) from
// stdin; processes lines i with i % B == A (argv: A B maxdepth). Prints per-state result and a summary.
// Memo keeps full keys (no hash-only matches), so results are exact.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXV 20
#define K 4
typedef struct { int k; uint32_t adj[MAXV]; uint8_t lab[MAXV][K]; } St;
static int NU, cen[K], cap[K];
static long nodes;
static int has_ip_rec(const St*s,int last,int len,uint32_t blocked){
  if(len>=8) return 1;
  uint32_t m=s->adj[last]&~blocked, nb=blocked|s->adj[last];
  while(m){int w=__builtin_ctz(m); m&=m-1; if(has_ip_rec(s,w,len+1,nb|(1u<<w))) return 1;}
  return 0;
}
static int has_ip(const St*s){ for(int v=0;v<s->k;v++) if(has_ip_rec(s,v,1,1u<<v)) return 1; return 0; }
static int best_;
static void lip_rec(const St*s,int last,int len,uint32_t blocked){
  if(len>best_)best_=len;
  uint32_t m=s->adj[last]&~blocked, nb=blocked|s->adj[last];
  while(m){int w=__builtin_ctz(m); m&=m-1; lip_rec(s,w,len+1,nb|(1u<<w));}
}
// memo
typedef struct { uint8_t used; uint8_t k; int8_t wd, ld; uint32_t adj[MAXV]; uint8_t lab[MAXV][K]; } Ent;
static Ent *T; static uint64_t TS;
static uint64_t hsh(const St*s){ uint64_t h=1469598103934665603ULL^s->k;
  for(int i=0;i<s->k;i++){ h=(h^s->adj[i])*1099511628211ULL; for(int j=0;j<K;j++) h=(h^s->lab[i][j])*1099511628211ULL;} return h; }
static Ent* look(const St*s,int create){
  uint64_t h=hsh(s)&(TS-1);
  for(int p=0;p<8;p++){ Ent*e=&T[(h+p)&(TS-1)];
    if(!e->used){ if(!create) return NULL; e->used=1; e->k=s->k; e->wd=-1; e->ld=-1; memcpy(e->adj,s->adj,sizeof e->adj); memcpy(e->lab,s->lab,sizeof e->lab); return e; }
    if(e->k==s->k && !memcmp(e->adj,s->adj,sizeof(uint32_t)*s->k) && !memcmp(e->lab,s->lab,K*s->k)) return e; }
  if(!create) return NULL;
  Ent*e=&T[h]; e->used=1; e->k=s->k; e->wd=-1; e->ld=-1; memcpy(e->adj,s->adj,sizeof e->adj); memcpy(e->lab,s->lab,sizeof e->lab); return e;
}
static int win(const St*s,int depth);
// enumerate neighbour sets containing must, C4-free w.r.t. revealed graph (same as nbr_sets)
static int nsets(const St*s,uint32_t must,uint32_t*out){
  int k=s->k, cnt=0; int M[MAXV],nm=0;
  for(int u=0;u<k;u++) if(must>>u&1) M[nm++]=u;
  for(int a=0;a<nm;a++)for(int b=a+1;b<nm;b++) if(s->adj[M[a]]&s->adj[M[b]]) return 0;
  int O[MAXV],no=0;
  for(int u=0;u<k;u++){ if(must>>u&1) continue; int ok=1; for(int a=0;a<nm;a++) if(s->adj[u]&s->adj[M[a]]){ok=0;break;} if(ok) O[no++]=u; }
  // DFS over subsets of O with pairwise no common neighbour
  uint32_t stackS[64]; int stackI[64]; int sp=0;
  stackS[0]=must; stackI[0]=0; sp=1;
  while(sp){ sp--; uint32_t S=stackS[sp]; int i=stackI[sp];
    if(i==no){ out[cnt++]=S; continue; }
    stackS[sp]=S; stackI[sp]=i+1; sp++;
    int u=O[i], ok=1; uint32_t m=S&~must;
    while(m){int x=__builtin_ctz(m); m&=m-1; if(s->adj[u]&s->adj[x]){ok=0;break;}}
    if(ok){ stackS[sp]=S|(1u<<u); stackI[sp]=i+1; sp++; }
  }
  return cnt;
}
static int cd(const St*s,int i,int j){ return s->lab[cen[j]][i]; }
// AND over all children; fixi<0 means no fixed coordinate
static int and_add(const St*s,uint32_t must,int fixi,int fixv,int depth){
  static uint32_t bufs[16][1<<15];
  uint32_t *sets=bufs[depth]; int ns=nsets(s,must,sets);
  for(int q=0;q<ns;q++){ uint32_t S=sets[q];
    int lo[K],hi[K],bad=0;
    for(int i=0;i<K;i++){ lo[i]=1; hi[i]=cap[i];
      uint32_t m=S; while(m){int t=__builtin_ctz(m); m&=m-1; int l=s->lab[t][i]; if(l-1>lo[i])lo[i]=l-1; if(l+1<hi[i])hi[i]=l+1;}
      if(i==fixi){ if(fixv<lo[i]||fixv>hi[i]){bad=1;break;} lo[i]=hi[i]=fixv; }
      if(lo[i]>hi[i]){bad=1;break;}
      if(!(S>>cen[i]&1)){ if(lo[i]<2)lo[i]=2; } else { if(hi[i]>1)hi[i]=1; }
      if(lo[i]>hi[i]){bad=1;break;}
    }
    if(bad) continue;
    St c=*s; int k=s->k; c.k=k+1; c.adj[k]=S;
    for(int u=0;u<k;u++) if(S>>u&1) c.adj[u]|=1u<<k;
    int L[K];
    for(L[0]=lo[0];L[0]<=hi[0];L[0]++)for(L[1]=lo[1];L[1]<=hi[1];L[1]++)for(L[2]=lo[2];L[2]<=hi[2];L[2]++)for(L[3]=lo[3];L[3]<=hi[3];L[3]++){
      int ok=1;
      for(int i=0;i<K&&ok;i++)for(int j=i+1;j<K;j++){ int d=cd(s,i,j); if(abs(L[i]-L[j])>d||d>L[i]+L[j]){ok=0;break;} }
      if(!ok) continue;
      for(int i=0;i<K;i++) c.lab[k][i]=L[i];
      if(!win(&c,depth-1)) return 0;
    }
  }
  return 1;
}
static int win(const St*s,int depth){
  nodes++;
  if(has_ip(s)) return 1;
  if(depth<=0) return 0;
  Ent*e=look(s,0);
  if(e){ if(e->wd>=0 && e->wd<=depth) return 1; if(e->ld>=0 && e->ld>=depth) return 0; }
  int k=s->k, sc[MAXV], ord[MAXV];
  for(int v=0;v<k;v++){ best_=0; lip_rec(s,v,1,1u<<v); sc[v]=best_; ord[v]=v; }
  for(int a=0;a<k;a++)for(int b=a+1;b<k;b++) if(sc[ord[b]]>sc[ord[a]]){int t=ord[a];ord[a]=ord[b];ord[b]=t;}
  int res=0;
  if(k<MAXV-1) for(int oi=0;oi<k&&!res;oi++){ int x=ord[oi];
    for(int i=0;i<K&&!res;i++){ if(cen[i]==x) continue; int d=s->lab[x][i]; uint32_t m=s->adj[x]; int ok=0;
      while(m){int t=__builtin_ctz(m); m&=m-1; if(s->lab[t][i]==d-1){ok=1;break;}}
      if(!ok && and_add(s,1u<<x,i,d-1,depth)) res=1; }
    if(!res && x>=1 && x<=NU){ uint32_t m=s->adj[x]; int ok=0;
      while(m){int t=__builtin_ctz(m); m&=m-1; if(s->lab[t][0]==2){ok=1;break;}}
      if(!ok && and_add(s,1u<<x,0,2,depth)) res=1; }
  }
  e=look(s,1);
  if(res){ if(e->wd<0||depth<e->wd) e->wd=depth; } else { if(depth>e->ld) e->ld=depth; }
  return res;
}
int main(int argc,char**argv){
  int A=atoi(argv[1]),B=atoi(argv[2]),D=atoi(argv[3]); int lg=argc>4?atoi(argv[4]):22;
  TS=1ULL<<lg; T=calloc(TS,sizeof(Ent));
  char line[4096]; long idx=-1, solved=0, unsolved=0;
  while(fgets(line,sizeof line,stdin)){ idx++; if(idx%B!=A) continue;
    char*p=line; St s; memset(&s,0,sizeof s);
    s.k=strtol(p,&p,10); NU=strtol(p,&p,10);
    for(int i=0;i<K;i++) cen[i]=strtol(p,&p,10);
    for(int i=0;i<K;i++) cap[i]=strtol(p,&p,10);
    for(int i=0;i<s.k;i++) s.adj[i]=strtol(p,&p,10);
    for(int i=0;i<s.k;i++) for(int j=0;j<K;j++) s.lab[i][j]=strtol(p,&p,10);
    int d, w=0; for(d=1; d<=D; d++){ if(win(&s,d)){w=1;break;} }
    if(w){ solved++; printf("%ld WIN %d\n",idx,d); } else { unsolved++; printf("%ld OPEN\n",idx); }
    fflush(stdout);
    if((solved+unsolved)%200==0){ memset(T,0,TS*sizeof(Ent)); }
  }
  fprintf(stderr,"shard %d/%d solved %ld unsolved %ld nodes %ld\n",A,B,solved,unsolved,nodes);
  return 0;
}
