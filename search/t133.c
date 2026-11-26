#include <stdio.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned int U;
int n; U adj[32];
int alpha(U m){ if(!m) return 0; int v=__builtin_ctz(m); int a=alpha(m&~(1u<<v)); int b=1+alpha(m&~(1u<<v)&~adj[v]); return a>b?a:b;}
int best;
void dfs(int v,U inpath,U forb,int len){ // forb: vertices adjacent to path except last
  if(len>best)best=len;
  U c=adj[v]&~inpath&~forb;
  while(c){int w=__builtin_ctz(c); c&=c-1;
    dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);}
}
int main(int argc,char**argv){ char s[256]; long cnt=0;
  // stats: for r in 1..5, for path value: max l
  static double maxl[8][20]; for(int i=0;i<8;i++)for(int j=0;j<20;j++)maxl[i][j]=-1;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int k=0,bit=0; char*p=s+1; int x=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int ecc[32]; int r=99,dm=0;
    for(int s0=0;s0<n;s0++){ U seen=1u<<s0,fr=seen; int d=0; while(1){U nf=0; U m=fr; while(m){int b=__builtin_ctz(m);m&=m-1;nf|=adj[b];} nf&=~seen; if(!nf)break; seen|=nf; fr=nf; d++;} ecc[s0]=d; if(d<r)r=d; if(d>dm)dm=d;}
    int sa=0; for(int v=0;v<n;v++) sa+=alpha(adj[v]);
    best=0; for(int v=0;v<n;v++) dfs(v,1u<<v,0,1);
    double l=(double)sa/n; cnt++;
    if(l>maxl[r][best]) maxl[r][best]=l;
    if(r + l > best + 1e-9) { printf("CEX %s r=%d l=%f path=%d\n",s,r,l,best); }
  }
  fprintf(stderr,"graphs %ld\n",cnt);
  for(int r=1;r<8;r++)for(int j=0;j<20;j++) if(maxl[r][j]>=0) printf("r=%d path=%d maxl=%f\n",r,j,maxl[r][j]);
}
