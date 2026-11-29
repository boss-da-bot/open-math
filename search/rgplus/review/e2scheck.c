/* Referee check: E2S(l) strong form (e2_rgplus9_partial.md, used for l=7 in k4_n4.md / rgplus7_state.md):
   rooted girth-5 graph, ecc(r) <= 2, NO degree condition, L(r) <= l  =>  sum_{N2} s <= (l-3)|N2|.
   Tested with l = L(r) (strongest) for every root of eccentricity <= 2 of every connected girth>=5 graph from stdin. */
#include <stdio.h>
#include <string.h>
typedef unsigned int u32;
int n; u32 adj[32]; int best;
void dfs(int last,u32 blocked,int len){ if(len>best)best=len; u32 c=adj[last]&~blocked; while(c){int v=__builtin_ctz(c); c&=c-1; dfs(v,blocked|adj[last]|(1u<<v),len+1);} }
int main(){ char line[256]; long long roots=0,fails=0; int minsl[33]; for(int i=0;i<33;i++)minsl[i]=1<<30;
  while(fgets(line,sizeof line,stdin)){ char*s=line; n=s[0]-63; s++; memset(adj,0,sizeof adj); int k=0,bit=0,val=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){ if(bit==0){val=s[k++]-63;bit=6;} bit--; if(val>>bit&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    for(int r=0;r<n;r++){ u32 N1=adj[r]; u32 N2=0; for(int v=0;v<n;v++) if(N1>>v&1) N2|=adj[v]; N2&=~N1&~(1u<<r);
      if((1u<<r|N1|N2)!=((n==32)?0xffffffffu:((1u<<n)-1))) continue;
      best=0; dfs(r,1u<<r,1); roots++;
      int X=0; for(int v=0;v<n;v++) if(N2>>v&1) X+=__builtin_popcount(adj[v]&N2);
      int sl=(best-3)*__builtin_popcount(N2)-X; if(sl<minsl[best])minsl[best]=sl;
      if(sl<0){fails++; if(fails<5)fprintf(stderr,"E2S fail %s r=%d L=%d\n",line,r,best);} } }
  printf("E2S: ecc<=2 roots %lld failures %lld\n",roots,fails);
  for(int L=0;L<33;L++) if(minsl[L]<(1<<30)) printf("  L=%d min slack (L-3)|N2|-X = %d\n",L,minsl[L]);
}
