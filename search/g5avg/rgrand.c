// Random maximal rooted girth-5 graphs with L(root) <= LMAX: add random edges keeping girth >= 5 and L(0) <= LMAX,
// then repeatedly delete non-root vertices of degree < DMIN, keep the root's component. Report the best 2m/(n-1).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned int U; int n,LMAX,DMIN; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; if(best>LMAX) return; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1); if(best>LMAX) return;} }
int distle3(int a,int b){ U fr=1u<<a, seen=fr; for(int d=0;d<3;d++){U nf=0,m=fr; while(m){int x=__builtin_ctz(m);m&=m-1;nf|=adj[x];} nf&=~seen; if(nf>>b&1) return 1; seen|=nf; fr=nf;} return 0; }
unsigned long long rs; unsigned rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return (unsigned)(rs>>20);}
int main(int argc,char**argv){ n=atoi(argv[1]); LMAX=atoi(argv[2]); DMIN=atoi(argv[3]); rs=atoll(argv[4])*2654435761ULL+11; int reps=atoi(argv[5]);
  double bestd=0; U bA[32]; int bn=0;
  int pa[1024],pb[1024],np=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){pa[np]=i;pb[np]=j;np++;}
  for(int rep=0;rep<reps;rep++){ memset(adj,0,sizeof adj);
    for(int k=np-1;k>0;k--){int j=rnd()%(k+1); int t=pa[k];pa[k]=pa[j];pa[j]=t; t=pb[k];pb[k]=pb[j];pb[j]=t;}
    for(int k=0;k<np;k++){int a=pa[k],b=pb[k]; if(distle3(a,b)) continue; adj[a]|=1u<<b; adj[b]|=1u<<a; best=0; dfs(0,1u,0,1); if(best>LMAX){adj[a]&=~(1u<<b); adj[b]&=~(1u<<a);} }
    U alive=(n==32)?~0u:((1u<<n)-1); int ch=1; while(ch){ch=0; for(int v=1;v<n;v++) if(alive>>v&1){ if(__builtin_popcount(adj[v]&alive)<DMIN){alive&=~(1u<<v); ch=1;} } }
    U fr=1,seen=1; while(fr){U nf=0,m=fr; while(m){int x=__builtin_ctz(m);m&=m-1;nf|=adj[x];} nf&=alive&~seen; seen|=nf; fr=nf;} alive=seen;
    int k=__builtin_popcount(alive); if(k<2) continue; int e2=0; for(int v=0;v<n;v++) if(alive>>v&1) e2+=__builtin_popcount(adj[v]&alive);
    double d=(double)e2/(k-1); if(d>bestd){bestd=d; bn=k; for(int v=0;v<n;v++) bA[v]=(alive>>v&1)?adj[v]&alive:0;} }
  printf("n<=%d LMAX %d DMIN %d reps %d: best 2m/(n-1) = %.4f on %d vertices (RG+ bound %d)\n",n,LMAX,DMIN,reps,bestd,bn,LMAX-1);
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(bA[i]>>j&1) fprintf(stderr,"%d %d\n",i,j); }
