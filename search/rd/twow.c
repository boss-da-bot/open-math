// worst-case two-ended maximal extension from diametral geodesics (and from any geodesic): min slack vs D+delta and vs dist+delta
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int D[32][32]; int gy,gx,worst;
static inline U nb(U m){U r=0; while(m){int b=__builtin_ctz(m);m&=m-1;r|=adj[b];} return r;}
void ext2(int a,int b,U P,int len){ U ca=adj[a]&~P&~nb(P&~(1u<<a)); U cb=adj[b]&~P&~nb(P&~(1u<<b)); if(!ca&&!cb){ if(len<worst)worst=len; return;}
  while(ca){int w=__builtin_ctz(ca);ca&=ca-1; ext2(w,b,P|(1u<<w),len+1);}
  while(cb){int w=__builtin_ctz(cb);cb&=cb-1; ext2(a,w,P|(1u<<w),len+1);} }
void geo(int v,U P,int len){ if(v==gy){ ext2(gx,gy,P,len); return;}
  U c=adj[v]; while(c){int w=__builtin_ctz(c); c&=c-1; if(D[w][gy]==D[v][gy]-1) geo(w,P|(1u<<w),len+1);} }
int main(){ char s[256]; long cnt=0; int ms=99, msd=99;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int dm=0,dl=99; static int msb[32]; static int init=0; if(!init){for(int i=0;i<32;i++)msb[i]=99;init=1;} for(int a=0;a<n;a++){ for(int b=0;b<n;b++)D[a][b]=-1; D[a][a]=0; U seen=1u<<a,fr=seen; int d=0; while(1){U nf=0,m=fr; while(m){int b=__builtin_ctz(m);m&=m-1;nf|=adj[b];} nf&=~seen; if(!nf)break; d++; U t=nf; while(t){int b=__builtin_ctz(t);t&=t-1;D[a][b]=d;} seen|=nf; fr=nf;} if(d>dm)dm=d; int dg=__builtin_popcount(adj[a]); if(dg<dl)dl=dg; }
    cnt++;
    for(int a=0;a<n;a++)for(int y=a+1;y<n;y++) if(D[a][y]>=2){ gx=a; gy=y; worst=99; geo(a,1u<<a,1); int sl=worst-(D[a][y]+dl);
        if(sl<ms){ms=sl; printf("anygeo minslack %d dist=%d D=%d dl=%d %s",sl,D[a][y],dm,dl,s);} if(sl<msb[dl]){msb[dl]=sl; printf("delta %d minslack %d dist %d %s",dl,sl,D[a][y],s);} if(D[a][y]==dm && sl<msd){msd=sl; printf("diam minslack %d D=%d dl=%d %s",sl,dm,dl,s);} }
  }
  printf("graphs %ld minslack(any geo) %d minslack(diam) %d\n",cnt,ms,msd); }
