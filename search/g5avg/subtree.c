// For rooted girth-5 graphs (non-root deg >= 2) with L = L(r): BFS tree with lowest-index parent.
// For each N1 vertex p, S(p) = sum over the BFS subtree of p of (deg(v) - (L-1)). Report max S(p)
// (also max over the best choice of parents is NOT tried here). RG+ <=> sum_p S(p) <= -|N1|.
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best) best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; long cnt=0,bad=0; int mx=-999; char ms[256]="";
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int low=0,lv=-1; for(int a=0;a<n;a++){int d=__builtin_popcount(adj[a]); if(d<2){low++; lv=a;}} if(low>1) continue;
    for(int r=0;r<n;r++){ if(low==1 && r!=lv) continue; best=0; dfs(r,1u<<r,0,1); int L=best; cnt++;
      int dep[32],par[32],top[32]; for(int i=0;i<n;i++)dep[i]=-1; dep[r]=0; int q[32],h=0,tl=0; q[tl++]=r;
      while(h<tl){int v=q[h++]; for(int w=0;w<n;w++) if((adj[v]>>w&1)&&dep[w]<0){dep[w]=dep[v]+1;par[w]=v;q[tl++]=w;}}
      int S[32]={0}; for(int i=1;i<tl;i++){int v=q[i]; top[v]=(dep[v]==1)?v:top[par[v]]; S[top[v]]+=__builtin_popcount(adj[v])-(L-1);}
      for(int w=0;w<n;w++) if(dep[w]==1){ if(S[w]>mx){mx=S[w]; sprintf(ms,"root %d p %d L %d %s",r,w,L,s);} if(S[w]>-1) bad++; } } }
  printf("rooted %ld, N1-subtrees with S > -1: %ld, max S %d at %s\n",cnt,bad,mx,ms); }
