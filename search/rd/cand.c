// test candidate lemmas toward (RD): path >= rad + delta for C4-free, delta>=3 (path = #vertices)
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int D[32][32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
// extension from end v: returns max len, and *mn = min length of a maximal extension
int emax, emin;
void ext(int v,U inpath,U forb,int len){ U c=adj[v]&~inpath&~forb; if(!c){ if(len<emin)emin=len; }
  if(len>emax)emax=len; while(c){int w=__builtin_ctz(c); c&=c-1; ext(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
// enumerate geodesics x..y; call ext at y
int gy; void geo(int v,U inpath,U forb,int len){ if(v==gy){ ext(v,inpath,forb,len); return;}
  U c=adj[v]; while(c){int w=__builtin_ctz(c); c&=c-1; if(D[w][gy]==D[v][gy]-1) geo(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; long vF=0,cnt=0,vA=0,vB=0,vBall=0,vC=0,vCr=0,vE=0; int mA=99,mB=99,mC=99;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int ecc[32],r=99,dm=0,dl=99;
    for(int a=0;a<n;a++){ for(int b=0;b<n;b++)D[a][b]=-1; D[a][a]=0; U seen=1u<<a,fr=seen; int d=0; while(1){U nf=0,m=fr; while(m){int b=__builtin_ctz(m);m&=m-1;nf|=adj[b];} nf&=~seen; if(!nf)break; d++; U t=nf; while(t){int b=__builtin_ctz(t);t&=t-1;D[a][b]=d;} seen|=nf; fr=nf;} ecc[a]=d; if(d<r)r=d; if(d>dm)dm=d; int dg=__builtin_popcount(adj[a]); if(dg<dl)dl=dg; }
    best=0; for(int v=0;v<n;v++) dfs(v,1u<<v,0,1); cnt++;
    // A: path >= diam + delta
    if(best-(dm+dl)<mA){mA=best-(dm+dl); printf("A minslack %d r%d dm%d dl%d path%d %s",mA,r,dm,dl,best,s);} if(best<dm+dl)vA++;
    // B: for every centre x, best geodesic-anchored ext to some y at dist r reaches r+dl ; Ball: for every x, y with D=ecc(x): reaches ecc(x)+dl? (anchored at y)
    int Fok=0, Bok=1, Ballok=1, Cok=1, Crok=1, Eok=1;
    for(int a=0;a<n;a++){ int bx=0; for(int y=0;y<n;y++) if(D[a][y]==ecc[a]){ gy=y; emax=0; emin=99; geo(a,1u<<a,0,1); if(emax>bx)bx=emax;
          if(emax<ecc[a]+dl) Ballok=0;
          if(ecc[a]==dm){ if(emin<dm+dl)Cok=0; if(emin<r+dl)Crok=0; } }
      if(ecc[a]==r && bx<r+dl){Bok=0;}
      if(bx< r+dl) Eok=0; if(bx>=r+dl) Fok=1; }
    if(!Fok){vF++; printf("F fail r%d dl%d path%d %s",r,dl,best,s);} if(!Bok)vB++; if(!Ballok)vBall++; if(!Cok)vC++; if(!Crok)vCr++; if(!Eok)vE++;
    if(0) printf("B fail r%d dl%d path%d %s",r,dl,best,s);
  }
  printf("F(exists anchored) viol %ld ",vF); printf("graphs %ld A(path>=diam+d) viol %ld | B(centre anchored) viol %ld | Ball(every x anchored, >=ecc+d) viol %ld | E(every x anchored >= rad+d) viol %ld | C(any greedy from diam geodesic >= diam+d) viol %ld | Cr(>= rad+d) viol %ld\n",cnt,vA,vB,vBall,vE,vC,vCr);
}
