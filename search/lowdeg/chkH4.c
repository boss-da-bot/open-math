// Independent checker for the gameH4 claim (written separately from gameH4c.c): adjacency matrices,
// brute force over all neighbour subsets of the revealed vertices (with a direct C4 test on the new graph)
// and over all label vectors in [1..cap]^4 (with direct distance-consistency tests), moves tried in index
// order, memo with full keys. Input: dump_init.py lines; argv: A B, and each state is checked at depth D
// given by a results file line "idx WIN D" read from argv[3].
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MV 20
typedef struct { int n; unsigned char a[MV][MV]; unsigned char L[MV][4]; } G;
static int NU, C[4], CAP[4]; static long nodes;
static int ip(const G*g,int*path,int len){
  if(len==8) return 1;
  int last=path[len-1];
  for(int w=0;w<g->n;w++){ if(!g->a[last][w]) continue; int ok=1;
    for(int i=0;i<len;i++){ if(path[i]==w){ok=0;break;} if(i<len-1 && g->a[path[i]][w]){ok=0;break;} }
    if(ok){ path[len]=w; if(ip(g,path,len+1)) return 1; } }
  return 0;
}
static int hasP8(const G*g){ int path[8]; for(int s=0;s<g->n;s++){ path[0]=s; if(ip(g,path,1)) return 1;} return 0; }
static int c4free_new(const G*g){ // g already contains the new vertex n-1; check every pair has <= 1 common nbr
  int n=g->n;
  for(int x=0;x<n;x++) for(int y=x+1;y<n;y++){ int c=0; for(int z=0;z<n;z++) if(g->a[x][z]&&g->a[y][z]) c++; if(c>=2) return 0; }
  return 1;
}
static int lab_ok(const G*g,int v){ // consistency of vertex v's labels with everything
  for(int i=0;i<4;i++){ int l=g->L[v][i];
    if(l<0||l>CAP[i]) return 0;
    if((l==0)!=(v==C[i])) return 0;
    if(v!=C[i] && (l==1)!=(g->a[v][C[i]]==1)) return 0;
    for(int w=0;w<g->n;w++) if(g->a[v][w] && abs(l-g->L[w][i])>1) return 0;
    for(int j=0;j<4;j++){ int d=g->L[C[j]][i]; if(abs(l-g->L[v][j])>d || d>l+g->L[v][j]) return 0; } }
  return 1;
}
// memo
typedef struct { char used; signed char res; signed char dep; G g; } E;
static E*T; static unsigned long TS;
static unsigned long hh(const G*g){ unsigned long h=1469598103934665603UL^g->n; for(int i=0;i<g->n;i++){ for(int j=0;j<g->n;j++) h=(h^g->a[i][j])*1099511628211UL; for(int k=0;k<4;k++) h=(h^g->L[i][k])*1099511628211UL; } return h; }
static int same(const G*x,const G*y){ if(x->n!=y->n) return 0; for(int i=0;i<x->n;i++){ if(memcmp(x->a[i],y->a[i],x->n)) return 0; if(memcmp(x->L[i],y->L[i],4)) return 0;} return 1; }
static int W(const G*g,int d);
static int move_ok(const G*g,int x,int fi,int fv,int d){ // all children of revealing a new neighbour of x
  int n=g->n; G c; 
  for(unsigned long S=0;S<(1UL<<n);S++){ if(!(S>>x&1)) continue;
    c=*g; c.n=n+1; memset(c.a[n],0,sizeof c.a[n]); for(int u=0;u<=n;u++) c.a[u][n]=0;
    for(int u=0;u<n;u++) if(S>>u&1){ c.a[u][n]=1; c.a[n][u]=1; }
    if(!c4free_new(&c)) continue;
    int l[4];
    for(l[0]=1;l[0]<=CAP[0];l[0]++)for(l[1]=1;l[1]<=CAP[1];l[1]++)for(l[2]=1;l[2]<=CAP[2];l[2]++)for(l[3]=1;l[3]<=CAP[3];l[3]++){
      if(fi>=0 && l[fi]!=fv) continue;
      for(int i=0;i<4;i++) c.L[n][i]=l[i];
      if(!lab_ok(&c,n)) continue;
      if(!W(&c,d-1)) return 0;
    }
  }
  return 1;
}
static int W(const G*g,int d){
  nodes++;
  if(hasP8(g)) return 1;
  if(d==0 || g->n>=MV-1) return 0;
  unsigned long h=hh(g)%TS; E*e=NULL;
  for(int p=0;p<8;p++){ E*q=&T[(h+p)%TS]; if(q->used && same(&q->g,g)){ e=q; break; } }
  if(e){ if(e->res==1 && e->dep<=d) return 1; if(e->res==0 && e->dep>=d) return 0; }
  int r=0;
  for(int x=0;x<g->n && !r;x++){
    for(int i=0;i<4 && !r;i++){ if(x==C[i]) continue; int has=0;
      for(int w=0;w<g->n;w++) if(g->a[x][w] && g->L[w][i]==g->L[x][i]-1) has=1;
      if(!has && move_ok(g,x,i,g->L[x][i]-1,d)) r=1; }
    if(!r && x>=1 && x<=NU){ int has=0; for(int w=0;w<g->n;w++) if(g->a[x][w] && g->L[w][0]==2) has=1;
      if(!has && move_ok(g,x,0,2,d)) r=1; }
  }
  E*q=&T[h]; for(int p=0;p<8;p++){ E*z=&T[(h+p)%TS]; if(!z->used || same(&z->g,g)){ q=z; break; } }
  q->used=1; q->g=*g; q->res=r; q->dep=d;
  return r;
}
int main(int argc,char**argv){
  int A=atoi(argv[1]),B=atoi(argv[2]); FILE*rf=fopen(argv[3],"r");
  static int dep[200000]; memset(dep,-1,sizeof dep); long id; char w[16]; int dd;
  while(fscanf(rf,"%ld %15s",&id,w)==2){ if(!strcmp(w,"WIN")){ fscanf(rf,"%d",&dd); dep[id]=dd; } }
  TS=1UL<<20; T=calloc(TS,sizeof(E));
  char line[4096]; long idx=-1, ok=0, bad=0, skipped=0;
  while(fgets(line,sizeof line,stdin)){ idx++; if(idx%B!=A) continue;
    if(dep[idx]<0){ skipped++; continue; }
    char*p=line; G g; memset(&g,0,sizeof g); int k=strtol(p,&p,10); NU=strtol(p,&p,10);
    for(int i=0;i<4;i++) C[i]=strtol(p,&p,10);
    for(int i=0;i<4;i++) CAP[i]=strtol(p,&p,10);
    g.n=k; for(int i=0;i<k;i++){ long m=strtol(p,&p,10); for(int j=0;j<k;j++) g.a[i][j]=(m>>j)&1; }
    for(int i=0;i<k;i++) for(int j=0;j<4;j++) g.L[i][j]=strtol(p,&p,10);
    // initial consistency, independently checked
    int cons=c4free_new(&g); for(int v=0;v<k;v++) if(!lab_ok(&g,v)) cons=0;
    int r=W(&g,dep[idx]);
    if(r){ ok++; printf("%ld OK%s\n",idx,cons?"":" (inconsistent start)"); } else { bad++; printf("%ld FAIL\n",idx); }
    fflush(stdout);
    if((ok+bad)%100==0) memset(T,0,TS*sizeof(E));
  }
  fprintf(stderr,"chk %d/%d ok %ld fail %ld skipped(no WIN) %ld nodes %ld\n",A,B,ok,bad,skipped,nodes);
  return 0;
}
