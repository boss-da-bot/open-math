// Girth-5 connected graphs (geng -ctf, any min degree): for every root v with ecc(v) <= 2, test L(v) >= avgdeg + 2,
// i.e. 2m <= (L(v) - 2) n. Reports failures and the minimum slack (L - 2) n - 2m. Also restricted to min degree >= 2.
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best) best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; long roots=0,fail=0,fail2=0; int mn=1<<30,mn2=1<<30; char ms[256]="",ms2[256]="";
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int m2=0,mind=99; for(int a=0;a<n;a++){int d=__builtin_popcount(adj[a]); m2+=d; if(d<mind)mind=d;}
    for(int r=0;r<n;r++){ U s2=adj[r]|(1u<<r); U b=s2; U m=adj[r]; while(m){int y=__builtin_ctz(m);m&=m-1;b|=adj[y];}
      if(b!=((n==32)?~0u:((1u<<n)-1))) continue; roots++; best=0; dfs(r,1u<<r,0,1);
      int sl=(best-2)*n-m2; if(sl<mn){mn=sl;sprintf(ms,"root %d L %d %s",r,best,s);} if(sl<0) fail++;
      if(mind>=2){ if(sl<mn2){mn2=sl;sprintf(ms2,"root %d L %d %s",r,best,s);} if(sl<0) fail2++; } } }
  printf("ecc<=2 roots %ld: fails %ld, min slack %d at %s   min deg>=2: fails %ld, min slack %d at %s",roots,fail,mn,ms,fail2,mn2,ms2); }
