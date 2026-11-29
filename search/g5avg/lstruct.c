// Rooted girth-5 graphs (all non-root vertices of degree >= 2). For each L = L(r): min of def = (L-1)(n-1) - 2m,
// and min of def - |N1|, with an example. RG+ <=> def >= 0 (strict on data).
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best) best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; int md[33],md1[33]; long ct[33]={0}; char ex[33][256],ex1[33][256]; int exr[33],exr1[33]; for(int i=0;i<33;i++){md[i]=md1[i]=999;}
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int m2=0,low=0,lv=-1; for(int a=0;a<n;a++){int d=__builtin_popcount(adj[a]); m2+=d; if(d<2){low++; lv=a;}} if(low>1||n<2) continue;
    for(int r=0;r<n;r++){ if(low==1 && r!=lv) continue; best=0; dfs(r,1u<<r,0,1); int L=best; ct[L]++;
      int def=(L-1)*(n-1)-m2, d1=def-__builtin_popcount(adj[r]);
      if(def<md[L]){md[L]=def; strcpy(ex[L],s); exr[L]=r;} if(d1<md1[L]){md1[L]=d1; strcpy(ex1[L],s); exr1[L]=r;} } }
  for(int L=1;L<33;L++) if(ct[L]) printf("L=%d rooted %ld min def %d (r=%d %.*s) min def-|N1| %d (r=%d %.*s)\n",L,ct[L],md[L],exr[L],(int)strlen(ex[L])-1,ex[L],md1[L],exr1[L],(int)strlen(ex1[L])-1,ex1[L]); }
