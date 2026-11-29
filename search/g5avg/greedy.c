// Does the max-degree greedy induced path from x reach D+1 vertices (D = ceil avgdeg), for every x with deg(x) >= D?
// mode 0: ties to lowest index; mode 1: try all tie choices (greedy-with-backtracking over ties only)
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned int U; int n; U adj[32]; int deg[32]; int D, mode;
int go(int v,U inpath,U forb,int len){ if(len>=D+1) return 1; U c=adj[v]&~inpath&~forb; if(!c) return 0; int md=-1; U cc=c; while(cc){int w=__builtin_ctz(cc); cc&=cc-1; if(deg[w]>md) md=deg[w];}
  while(c){int w=__builtin_ctz(c); c&=c-1; if(deg[w]!=md) continue; if(go(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1)) return 1; if(mode==0) return 0;} return 0; }
int main(int argc,char**argv){ mode=atoi(argv[1]); char s[256]; long cnt=0,bad=0; int shown=0;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int m2=0; for(int a=0;a<n;a++){deg[a]=__builtin_popcount(adj[a]); m2+=deg[a];} if(m2/2<n) continue; D=(m2+n-1)/n; cnt++;
    int ok=1; for(int v=0;v<n;v++) if(deg[v]>=D && !go(v,1u<<v,0,1)){ok=0;break;}
    if(!ok){bad++; if(shown<3){printf("fail %s",s);shown++;}} }
  printf("mode %d graphs %ld greedy-fail %ld\n",mode,cnt,bad); }
