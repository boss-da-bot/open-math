// C4-free P7-free graphs (from geng -cf -d2) with no cheap set T, |T|<=K connected,
// cost(T) = 2*e(touching T) - 3*tri(touching T) <= 3|T|.  Prints survivors ("cores").
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned int U;
int n; U adj[32]; int best; int K=3; int PL=7;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; if(best>=PL)return; U c=adj[v]&~inpath&~forb;
  while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int ntri; int tri[600][3];
int cost(U T){ int e=0,t=0; for(int v=0;v<n;v++){ if(T>>v&1){ e+=__builtin_popcount(adj[v]&~T)*1; } }
  // edges touching T: edges inside T counted once
  int ein=0; for(int v=0;v<n;v++) if(T>>v&1) ein+=__builtin_popcount(adj[v]&T); e+=ein/2;
  for(int i=0;i<ntri;i++) if((T>>tri[i][0]&1)||(T>>tri[i][1]&1)||(T>>tri[i][2]&1)) t++;
  return 2*e-3*t; }
int found;
void grow(U T,int sz,U cand){ // enumerate connected sets containing T (simple, with duplicates)
  if(found) return;
  if(cost(T)<=3*sz){found=1;return;}
  if(sz==K) return;
  U nb=0; for(int v=0;v<n;v++) if(T>>v&1) nb|=adj[v]; nb&=~T;
  while(nb){int w=__builtin_ctz(nb); nb&=nb-1; grow(T|(1u<<w),sz+1,0); if(found)return;}
}
int main(int argc,char**argv){ if(argc>1)K=atoi(argv[1]); if(argc>2)PL=atoi(argv[2]);
 char s[256]; long tot=0,cores=0;
 while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0; char*p=s+1; int x=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
  tot++;
  best=0; for(int v=0;v<n&&best<PL;v++) dfs(v,1u<<v,0,1);
  if(best>=PL) continue;
  ntri=0; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if(adj[a]>>b&1) for(int c=b+1;c<n;c++) if((adj[a]>>c&1)&&(adj[b]>>c&1)){tri[ntri][0]=a;tri[ntri][1]=b;tri[ntri][2]=c;ntri++;}
  found=0; for(int v=0;v<n&&!found;v++) grow(1u<<v,1,0);
  if(found) continue;
  int E=0; for(int v=0;v<n;v++)E+=__builtin_popcount(adj[v]); E/=2;
  int mx=0; for(int v=0;v<n;v++){int d=__builtin_popcount(adj[v]),t=0; for(int i=0;i<ntri;i++) if(tri[i][0]==v||tri[i][1]==v||tri[i][2]==v) t++; if(d-t>mx)mx=d-t;}
  cores++; printf("CORE n=%d e=%d T=%d f=%d maxA=%d %s",n,E,ntri,2*E-3*ntri-3*n,mx,s); fflush(stdout);
 }
 fprintf(stderr,"tot %ld cores %ld\n",tot,cores);
}
