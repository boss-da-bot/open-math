// R5: for every diametral pair (x,y): some x-y geodesic extends at BOTH ends to >= diam+delta vertices?
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int D[32][32]; int gy,T,best;
static inline U nb(U m){U r=0; while(m){int b=__builtin_ctz(m);m&=m-1;r|=adj[b];} return r;}
void ext2(int a,int b,U P,int len){ if(len>best)best=len; if(best>=T)return;
  U ca=adj[a]&~P&~nb(P&~(1u<<a)); while(ca){int w=__builtin_ctz(ca);ca&=ca-1; ext2(w,b,P|(1u<<w),len+1); if(best>=T)return;}
  U cb=adj[b]&~P&~nb(P&~(1u<<b)); while(cb){int w=__builtin_ctz(cb);cb&=cb-1; ext2(a,w,P|(1u<<w),len+1); if(best>=T)return;} }
int gx;
int geoFail; void geo(int v,U P,int len){ if(v==gy){ best=0; ext2(gx,gy,P,len); if(best<T) geoFail=1; return;}
  U c=adj[v]; while(c){int w=__builtin_ctz(c); c&=c-1; if(D[w][gy]==D[v][gy]-1) geo(w,P|(1u<<w),len+1);} }
int main(){ char s[256]; long cnt=0,f=0;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int dm=0,dl=99; for(int a=0;a<n;a++){ for(int b=0;b<n;b++)D[a][b]=-1; D[a][a]=0; U seen=1u<<a,fr=seen; int d=0; while(1){U nf=0,m=fr; while(m){int b=__builtin_ctz(m);m&=m-1;nf|=adj[b];} nf&=~seen; if(!nf)break; d++; U t=nf; while(t){int b=__builtin_ctz(t);t&=t-1;D[a][b]=d;} seen|=nf; fr=nf;} if(d>dm)dm=d; int dg=__builtin_popcount(adj[a]); if(dg<dl)dl=dg; }
    cnt++; T=dm+dl; int bad=0;
    for(int a=0;a<n&&!bad;a++)for(int y=a+1;y<n;y++) if(D[a][y]==dm){ gx=a; gy=y; geoFail=0; geo(a,1u<<a,1); if(geoFail){bad=1; printf("R5every fail D=%d dl=%d best=%d %s",dm,dl,best,s); break;} }
    if(bad)f++; }
  printf("graphs %ld R5every fail %ld\n",cnt,f); }
