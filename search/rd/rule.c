// mine rules for (A) path >= diam + delta via diametral geodesic + extension at y
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int D[32][32]; int gx,gy;
int emax, fgw, fgb; // any-extension max; far-greedy worst-case; far-greedy best
void ext(int v,U inpath,U forb,int len){ if(len>emax)emax=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; ext(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
// far greedy: choose free neighbour with max dist from x; returns via min/max over ties
void fg(int v,U inpath,U forb,int len,int*mn,int*mx){ U c=adj[v]&~inpath&~forb; if(!c){ if(len<*mn)*mn=len; if(len>*mx)*mx=len; return;}
  int bd=-1; U t=c; while(t){int w=__builtin_ctz(t);t&=t-1; if(D[gx][w]>bd)bd=D[gx][w];}
  t=c; while(t){int w=__builtin_ctz(t);t&=t-1; if(D[gx][w]==bd) fg(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1,mn,mx);} }
int pairAny, geoAll; int T;
int fgwAll, fgbAny;
void geo(int v,U inpath,U forb,int len){ if(v==gy){ emax=0; ext(v,inpath,forb,len); if(emax>=T) pairAny=1; else geoAll=0;
     int mn=99,mx=0; fg(v,inpath,forb,len,&mn,&mx); if(mn<T) fgwAll=0; if(mx>=T) fgbAny=1; return;}
  U c=adj[v]; while(c){int w=__builtin_ctz(c); c&=c-1; if(D[w][gy]==D[v][gy]-1) geo(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; long cnt=0,f1=0,f2=0,f3=0,f4w=0,f4b=0,f4bAll=0;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int dm=0,dl=99; for(int a=0;a<n;a++){ for(int b=0;b<n;b++)D[a][b]=-1; D[a][a]=0; U seen=1u<<a,fr=seen; int d=0; while(1){U nf=0,m=fr; while(m){int b=__builtin_ctz(m);m&=m-1;nf|=adj[b];} nf&=~seen; if(!nf)break; d++; U t=nf; while(t){int b=__builtin_ctz(t);t&=t-1;D[a][b]=d;} seen|=nf; fr=nf;} if(d>dm)dm=d; int dg=__builtin_popcount(adj[a]); if(dg<dl)dl=dg; }
    cnt++; T=dm+dl; int allPairs=1, somePair=0, allPairGeo=1, fgwOK=1, fgbSome=0, fgbAllPairs=1;
    for(int a=0;a<n;a++)for(int y=0;y<n;y++) if(D[a][y]==dm){ gx=a; gy=y; pairAny=0; geoAll=1; fgwAll=1; fgbAny=0;
        geo(a,1u<<a,0,1);
        if(!pairAny) allPairs=0; else somePair=1; if(!geoAll) allPairGeo=0; if(!fgwAll) fgwOK=0; if(fgbAny) fgbSome=1; else fgbAllPairs=0; }
    if(!allPairs){f1++;} if(!somePair){f2++; printf("R2 FAIL %s",s);} if(!allPairGeo)f3++; if(!fgwOK)f4w++; if(!fgbSome){f4b++;} if(!fgbAllPairs)f4bAll++;
  }
  printf("graphs %ld | R1 every diam pair has geo+ext: fail %ld | R2 some diam pair: fail %ld | R3 every pair every geo: fail %ld | far-greedy worst everywhere: fail %ld | far-greedy best some pair: fail %ld | far-greedy best every pair: fail %ld\n",cnt,f1,f2,f3,f4w,f4b,f4bAll); }
