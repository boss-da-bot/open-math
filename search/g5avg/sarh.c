// SA: minimise path - avgdeg over connected girth>=5 graphs with min degree >=2, n<=32
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int pathlen(){best=0; for(int v=0;v<n;v++) dfs(v,1u<<v,0,1); return best;}
int distle3(int a,int b){ U fr=1u<<a, seen=fr; for(int d=0;d<3;d++){U nf=0,m=fr; while(m){int x=__builtin_ctz(m);m&=m-1;nf|=adj[x];} nf&=~seen; if(nf>>b&1) return 1; seen|=nf; fr=nf;} return 0; }
int connected(){ U fr=1, seen=1; while(fr){U nf=0,m=fr; while(m){int x=__builtin_ctz(m);m&=m-1;nf|=adj[x];} nf&=~seen; seen|=nf; fr=nf;} return seen==((n==32)?~0u:((1u<<n)-1)); }
int mindeg(){int md=99; for(int i=0;i<n;i++){int d=__builtin_popcount(adj[i]); if(d<md)md=d;} return md;}
int Lx(int v){best=0; dfs(v,1u<<v,0,1); return best;}
double score(){ if(!connected()||mindeg()<2) return 1e9; int e=0; for(int i=0;i<n;i++) e+=__builtin_popcount(adj[i]); double ad=(double)e/n; if(e/2<n) return 1e9; int D=(e+n-1)/n; double s=1e9; for(int x=0;x<n;x++) if(__builtin_popcount(adj[x])>=D){ double q=Lx(x)-ad-1; if(q<s) s=q; } return s; }
unsigned long long rs; double rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return (rs>>11)*(1.0/9007199254740992.0);} int ri(int k){return (int)(rnd()*k);}
int main(int argc,char**argv){ n=atoi(argv[1]); rs=atoll(argv[2])*2654435761ULL+1; long iters=atol(argv[3]);
  // start: cycle
  memset(adj,0,sizeof adj); for(int i=0;i<n;i++){int j=(i+1)%n; adj[i]|=1u<<j; adj[j]|=1u<<i;} for(int t=0;t<20*n*n;t++){int a=ri(n),b=ri(n); if(a!=b && !(adj[a]>>b&1) && !distle3(a,b)){adj[a]|=1u<<b; adj[b]|=1u<<a;}}
  double cur=score(), bestS=cur; U bestA[32]; memcpy(bestA,adj,sizeof adj); double T=1.0;
  for(long it=0;it<iters;it++){ T=1.0*(1-(double)it/iters)+0.01; int a=ri(n),b=ri(n); if(a==b) continue; U save[32]; memcpy(save,adj,sizeof adj);
    if(adj[a]>>b&1){ adj[a]&=~(1u<<b); adj[b]&=~(1u<<a);} else { if(distle3(a,b)) continue; adj[a]|=1u<<b; adj[b]|=1u<<a; }
    double s=score(); if(s<=cur || rnd()<exp((cur-s)/T)){cur=s; if(s<bestS){bestS=s; memcpy(bestA,adj,sizeof adj);}} else memcpy(adj,save,sizeof adj); }
  memcpy(adj,bestA,sizeof adj); int e=0; for(int i=0;i<n;i++) e+=__builtin_popcount(adj[i]);
  printf("n %d best RH slack (min L(x)-avgdeg-1, x of deg>=ceil avgdeg) %.4f path %d avgdeg %.3f\n",n,bestS,pathlen(),(double)e/n);
  printf("%d %d\n",n,e/2); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(adj[i]>>j&1) printf("%d %d\n",i,j); }
