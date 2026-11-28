// girth>=5 tests: G5 path>=avgdeg+2 ; RC rooted path from every vertex >= avgdeg + c
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; long cnt=0; double m1=99,m2=99,m3=99;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    double sd=0; for(int a=0;a<n;a++) sd+=__builtin_popcount(adj[a]); double ad=sd/n;
    int gmax=0,rmin=99,rmax=0; for(int v=0;v<n;v++){best=0; dfs(v,1u<<v,0,1); if(best>gmax)gmax=best; if(best<rmin)rmin=best;}
    cnt++;
    double t1=gmax-(ad+2), t2=rmin-ad;
    if(t1<m1){m1=t1;printf("G5 path>=ad+2 slack %.3f ad%.2f path%d %s",t1,ad,gmax,s);}
    if(t2<m2){m2=t2;printf("RC minroot-ad %.3f ad%.2f root%d %s",t2,ad,rmin,s);}
  }
  printf("graphs %ld G5 %.3f RC %.3f\n",cnt,m1,m2); }
