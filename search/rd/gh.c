// check: every maximal one-end greedy extension of ANY geodesic x..y has >= d(x,y)+ceil(delta/2) vertices (C4-free)
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int D[32][32]; int emin; int gy;
void ext(int v,U inpath,U forb,int len){ U c=adj[v]&~inpath&~forb; if(!c){ if(len<emin)emin=len; return;} while(c){int w=__builtin_ctz(c); c&=c-1; ext(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
void geo(int v,U inpath,U forb,int len){ if(v==gy){ ext(v,inpath,forb,len); return;} U c=adj[v]; while(c){int w=__builtin_ctz(c); c&=c-1; if(D[w][gy]==D[v][gy]-1) geo(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; long cnt=0,viol=0; int ms=99;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int dl=99; for(int a=0;a<n;a++){ for(int b=0;b<n;b++)D[a][b]=-1; D[a][a]=0; U seen=1u<<a,fr=seen; int d=0; while(1){U nf=0,m=fr; while(m){int b=__builtin_ctz(m);m&=m-1;nf|=adj[b];} nf&=~seen; if(!nf)break; d++; U t=nf; while(t){int b=__builtin_ctz(t);t&=t-1;D[a][b]=d;} seen|=nf; fr=nf;} int dg=__builtin_popcount(adj[a]); if(dg<dl)dl=dg; }
    cnt++; int bad=0;
    for(int a=0;a<n;a++)for(int y=0;y<n;y++) if(D[a][y]>=2){ gy=y; emin=99; geo(a,1u<<a,0,1); int sl=emin-(D[a][y]+(dl+1)/2); if(sl<ms){ms=sl;printf("minslack %d d=%d dl=%d %s",sl,D[a][y],dl,s);} if(sl<0)bad=1; }
    if(bad)viol++; }
  printf("graphs %ld viol %ld minslack %d\n",cnt,viol,ms); }
