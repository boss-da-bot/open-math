// rad-2 girth>=5 graphs: print those with path - (2+avgdeg) < thr
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(int argc,char**argv){ double thr=atof(argv[1]); char s[256]; long cnt=0,r2=0; double mn=99;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int r=99; for(int a=0;a<n;a++){ U seen=1u<<a,fr=seen; int d=0; while(1){U nf=0,m=fr; while(m){int b=__builtin_ctz(m);m&=m-1;nf|=adj[b];} nf&=~seen; if(!nf)break; seen|=nf; fr=nf; d++;} if(d<r)r=d; }
    cnt++; if(r!=2) continue; r2++;
    double sd=0; int dmin=99,dmax=0; for(int a=0;a<n;a++){int d=__builtin_popcount(adj[a]); sd+=d; if(d<dmin)dmin=d; if(d>dmax)dmax=d;}
    best=0; for(int v=0;v<n;v++) dfs(v,1u<<v,0,1);
    double sl=best-(2+sd/n); if(sl<mn)mn=sl;
    if(sl<thr) printf("slack %.3f n%d ad%.3f dmin%d dmax%d path%d %s",sl,n,sd/n,dmin,dmax,best,s);
  }
  printf("graphs %ld rad2 %ld minslack %.3f\n",cnt,r2,mn); }
