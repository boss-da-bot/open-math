// SA: maximise 2m/(n-1) over rooted girth>=5 graphs (root 0) with L(0) <= LMAX and non-root degrees >= DMIN.
// Infeasible states get a penalty. Prints best density and compares with RG+ bound LMAX-1.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned int U; int n,LMAX,DMIN; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; if(best>LMAX) return; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1); if(best>LMAX) return;} }
int distle3(int a,int b){ U fr=1u<<a, seen=fr; for(int d=0;d<3;d++){U nf=0,m=fr; while(m){int x=__builtin_ctz(m);m&=m-1;nf|=adj[x];} nf&=~seen; if(nf>>b&1) return 1; seen|=nf; fr=nf;} return 0; }
int connected(){ U fr=1, seen=1; while(fr){U nf=0,m=fr; while(m){int x=__builtin_ctz(m);m&=m-1;nf|=adj[x];} nf&=~seen; seen|=nf; fr=nf;} return seen==((n==32)?~0u:((1u<<n)-1)); }
double score(){ int e=0,pen=0; for(int i=0;i<n;i++){int d=__builtin_popcount(adj[i]); e+=d; if(i>0 && d<DMIN) pen+=20*(DMIN-d);} if(!connected()) pen+=50;
  best=0; dfs(0,1u,0,1); if(best>LMAX) pen+=20*(best-LMAX); return (double)e/(n-1) - pen; }
unsigned long long rs; double rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return (rs>>11)*(1.0/9007199254740992.0);} int ri(int k){return (int)(rnd()*k);}
int main(int argc,char**argv){ n=atoi(argv[1]); LMAX=atoi(argv[2]); DMIN=atoi(argv[3]); rs=atoll(argv[4])*2654435761ULL+7; long it=atol(argv[5]);
  memset(adj,0,sizeof adj); for(int i=1;i<n;i++){int j=ri(i); adj[i]|=1u<<j; adj[j]|=1u<<i;}
  double cur=score(), bS=-1e9; U bA[32];
  for(long k=0;k<it;k++){ double T=0.5*(1-(double)k/it)+0.005; int a=ri(n),b=ri(n); if(a==b) continue; U sv[32]; memcpy(sv,adj,sizeof adj);
    if(adj[a]>>b&1){adj[a]&=~(1u<<b);adj[b]&=~(1u<<a);} else { if(distle3(a,b)) continue; adj[a]|=1u<<b; adj[b]|=1u<<a; }
    double s=score(); if(s>=cur || rnd()<exp((s-cur)/T)){cur=s; if(s>bS){bS=s; memcpy(bA,adj,sizeof adj);}} else memcpy(adj,sv,sizeof adj); }
  memcpy(adj,bA,sizeof adj); int e=0; for(int i=0;i<n;i++) e+=__builtin_popcount(adj[i]);
  printf("n %d LMAX %d DMIN %d best 2m/(n-1) %.4f (RG+ bound %d) feasible %s\n",n,LMAX,DMIN,(double)e/(n-1),LMAX-1, fabs(bS-(double)e/(n-1))<1e-9?"yes":"NO");
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(adj[i]>>j&1) fprintf(stderr,"%d %d\n",i,j); }
