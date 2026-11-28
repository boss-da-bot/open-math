// per-radius minimum of path - l, path - avgdeg, path - lambda_max, path - avg over v of (lambda(v)) restricted etc.
// C4-free connected graphs, graph6 input, n<=32
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int alpha(U m){ if(!m) return 0; int v=__builtin_ctz(m); U r=m&~(1u<<v); int a=alpha(r); int b=1+alpha(r&~adj[v]); return a>b?a:b; }
#define NC 4
const char*nm[NC]={"path-rad-avgdeg","path-rad-minDegAboveAvg","path-rad-ceil(avgdeg)","path-rad-maxdeg_of_ecc>=rad+1"};
int main(){ char s[256]; long cnt[8]={0}; double mn[8][NC]; char ex[8][NC][256]; for(int i=0;i<8;i++)for(int j=0;j<NC;j++)mn[i][j]=99;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int r=99; double sl=0,sd=0; int lmax=0;
    for(int a=0;a<n;a++){ U seen=1u<<a,fr=seen; int d=0; while(1){U nf=0,m=fr; while(m){int b=__builtin_ctz(m);m&=m-1;nf|=adj[b];} nf&=~seen; if(!nf)break; seen|=nf; fr=nf; d++;} if(d<r)r=d; int la=alpha(adj[a]); sl+=la; if(la>lmax)lmax=la; sd+=__builtin_popcount(adj[a]); }
    double l=sl/n, ad=sd/n; best=0; for(int v=0;v<n;v++) dfs(v,1u<<v,0,1);
    if(r>7) r=7; cnt[r]++;
    int mda=99; for(int a=0;a<n;a++){int dg=__builtin_popcount(adj[a]); if(dg>=ad-1e-9 && dg<mda) mda=dg;}
    int ca=(int)ad; if(ca<ad-1e-9) ca++;
    double t[NC]={best-r-ad,(double)best-r-mda,(double)best-r-ca,0};
    for(int j=0;j<3;j++) if(t[j]<mn[r][j]){mn[r][j]=t[j]; strcpy(ex[r][j],s);}
  }
  for(int r=1;r<8;r++) if(cnt[r]){ printf("rad %d graphs %ld:",r,cnt[r]); for(int j=0;j<3;j++) printf(" [%s] %.3f",nm[j],mn[r][j]); printf("\n"); for(int j=0;j<3;j++) printf("   ex %s %s",nm[j],ex[r][j]); } }
