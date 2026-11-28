// SA over connected C4-free graphs on n<=64 vertices: maximise rad + l - path (path capped), report graphs with l > LMIN.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long U;
int n; U adj[64]; int best, CAP;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; if(best>=CAP)return; U c=adj[v]&~inpath&~forb;
  while(c){int w=__builtin_ctzll(c); c&=c-1; dfs(w,inpath|(1ULL<<w),forb|adj[v]|(1ULL<<v),len+1); if(best>=CAP)return;} }
int pathcap(int cap){ CAP=cap; best=0; for(int v=0;v<n;v++){ dfs(v,1ULL<<v,0,1); if(best>=CAP) break;} return best; }
int hasC4edge(int u,int v){ // after adding uv: any C4 through uv? a~u (a!=v), b~v (b!=u), a~b, a!=b ; or u,v with >=2 common nbrs -> C4 u a v b
  U A=adj[u]&~(1ULL<<v), B=adj[v]&~(1ULL<<u);
  while(A){int a=__builtin_ctzll(A); A&=A-1; if(adj[a]&B&~(1ULL<<a)) return 1;}
  if(__builtin_popcountll(adj[u]&adj[v])>=2) return 1;
  return 0; }
int alphaM(U m){ if(!m) return 0; int v=__builtin_ctzll(m); U r=m&~(1ULL<<v); int a=alphaM(r); int b=1+alphaM(r&~adj[v]); return a>b?a:b; }
int rad(){ int r=99; U all=(n==64)?~0ULL:((1ULL<<n)-1); for(int s0=0;s0<n;s0++){ U seen=1ULL<<s0,fr=seen; int d=0; while(1){U nf=0,m=fr; while(m){int b=__builtin_ctzll(m);m&=m-1;nf|=adj[b];} nf&=~seen; if(!nf)break; seen|=nf; fr=nf; d++;} if(seen!=all) return -1; if(d<r)r=d;} return r; }
double LMIN;
double score(double *lo,int *ro,int *po){ int r=rad(); if(r<0) return -1e9; int sa=0; for(int v=0;v<n;v++) sa+=alphaM(adj[v]); double l=(double)sa/n;
  int cap=(int)floor(r+l)+5; int p=pathcap(cap); *lo=l; *ro=r; *po=p; double s= r + l - p; if(l<LMIN) s-= 10*(LMIN-l); return s; }
void pr(double l,int r,int p){ printf("n=%d r=%d l=%.4f path=%d%s slack=%.4f :",n,r,l,p,p>=CAP?"+":"",p-r-l); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(adj[i]>>j&1) printf(" %d-%d",i,j); printf("\n"); fflush(stdout);}
int main(int argc,char**argv){ n=atoi(argv[1]); long iters=atol(argv[2]); srand(atoi(argv[3])); LMIN=atof(argv[4]);
  // start: cycle + random C4-free edges
  memset(adj,0,sizeof adj); for(int i=0;i<n;i++){int j=(i+1)%n; adj[i]|=1ULL<<j; adj[j]|=1ULL<<i;}
  { int pairs[4096][2],np=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){pairs[np][0]=i;pairs[np][1]=j;np++;}
    for(int k=np-1;k>0;k--){int t=rand()%(k+1); int a=pairs[k][0],b=pairs[k][1]; pairs[k][0]=pairs[t][0];pairs[k][1]=pairs[t][1];pairs[t][0]=a;pairs[t][1]=b;}
    for(int k=0;k<np;k++){int u=pairs[k][0],v=pairs[k][1]; if(adj[u]>>v&1) continue; adj[u]|=1ULL<<v; adj[v]|=1ULL<<u; if(hasC4edge(u,v)||(adj[u]&adj[v])){adj[u]&=~(1ULL<<v); adj[v]&=~(1ULL<<u);} } }
  double l; int r,p; double cur=score(&l,&r,&p), bestsc=-1e9; fprintf(stderr,"init l=%f r=%d p=%d cur=%f\n",l,r,p,cur);
  for(long it=0;it<iters;it++){
    double T=0.6*(1-(double)it/iters)+0.02;
    int u=rand()%n, v=rand()%n; if(u==v) continue;
    int had=adj[u]>>v&1;
    adj[u]^=1ULL<<v; adj[v]^=1ULL<<u;
    if(!had && hasC4edge(u,v)){ adj[u]^=1ULL<<v; adj[v]^=1ULL<<u; continue; }
    double l2; int r2,p2; double s=score(&l2,&r2,&p2);
    if(s>=cur || exp((s-cur)/T) > (double)rand()/RAND_MAX){ cur=s; if(s>bestsc && l2>=LMIN){ bestsc=s; pr(l2,r2,p2);} }
    else { adj[u]^=1ULL<<v; adj[v]^=1ULL<<u; }
  }
  printf("final best %.4f\n",bestsc);
}
