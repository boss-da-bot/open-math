// rad-involving candidates on C4-free connected graphs (graph6, n<=32). min slack per candidate, split by delta>=3
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int alpha(U m){ if(!m) return 0; int v=__builtin_ctz(m); U r=m&~(1u<<v); int a=alpha(r); int b=1+alpha(r&~adj[v]); return a>b?a:b; }
#define NC 5
const char*nm[NC]={"R1 path>=2rad+delta-3","R2 path>=2rad+degen-3","R3 path>=2rad+l-3","R4 path>=2rad (delta>=3)","R5 path>=diam+rad+delta-3"};
int main(){ char s[256]; long cnt=0; double mn[2][NC]; for(int i=0;i<2;i++)for(int j=0;j<NC;j++)mn[i][j]=99;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int r=99,dm=0,dl=99; double sl=0;
    for(int a=0;a<n;a++){ U seen=1u<<a,fr=seen; int d=0; while(1){U nf=0,m=fr; while(m){int b=__builtin_ctz(m);m&=m-1;nf|=adj[b];} nf&=~seen; if(!nf)break; seen|=nf; fr=nf; d++;} if(d<r)r=d; if(d>dm)dm=d; sl+=alpha(adj[a]); int dg=__builtin_popcount(adj[a]); if(dg<dl)dl=dg; }
    double l=sl/n;
    U alive=(n==32)?~0u:((1u<<n)-1); int k=0; while(alive){ int mv=-1,md=99; U t=alive; while(t){int v=__builtin_ctz(t);t&=t-1; int dg=__builtin_popcount(adj[v]&alive); if(dg<md){md=dg;mv=v;}} if(md>k)k=md; alive&=~(1u<<mv);}
    best=0; for(int v=0;v<n;v++) dfs(v,1u<<v,0,1); cnt++;
    double t[NC]={best-(2.0*r+dl-3),best-(2.0*r+k-3),best-(2*r+l-3), dl>=3? best-2.0*r : 99, best-(dm+r+dl-3.0)};
    int g=dl>=3;
    for(int j=0;j<NC;j++) if(t[j]<mn[g][j]){mn[g][j]=t[j]; printf("%s d>=3:%d slack %.3f r%d D%d dl%d k%d l%.2f path%d %s",nm[j],g,t[j],r,dm,dl,k,l,best,s);}
  }
  printf("graphs %ld\n",cnt); for(int g=0;g<2;g++){printf("delta%s3:",g?">=":"<"); for(int j=0;j<NC;j++)printf(" [%s] %.3f",nm[j],mn[g][j]); printf("\n");} }
