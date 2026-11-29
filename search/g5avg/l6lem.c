// Tests the l=6 lemmas on rooted girth-5 graphs with L(r) <= 6 and non-root degrees >= 3:
//  (N3) every depth-3 vertex has degree <= 4;
//  (N2) a depth-2 vertex of degree >= 5 has s = d = 2 (only claimed when degree-3 non-root vertices are independent).
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best) best=len; if(best>6) return; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; long cnt=0,bad3=0,bad2=0,hi2=0,indep=0; int mx3=0;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int deg[32],low=0,lv=-1; for(int a=0;a<n;a++){deg[a]=__builtin_popcount(adj[a]); if(deg[a]<3){low++; lv=a;}} if(low>1) continue;
    for(int r=0;r<n;r++){ if(low==1 && r!=lv) continue; best=0; dfs(r,1u<<r,0,1); if(best>6) continue; cnt++;
      U L[12]; L[0]=1u<<r; U seen=L[0]; int k=0; while(L[k]){U nf=0,mm=L[k]; while(mm){int b=__builtin_ctz(mm);mm&=mm-1;nf|=adj[b];} nf&=~seen; seen|=nf; L[++k]=nf;}
      int ind=1; for(int a=0;a<n;a++) if(a!=r&&deg[a]==3) for(int b=0;b<n;b++) if(b!=r&&deg[b]==3&&(adj[a]>>b&1)) ind=0; indep+=ind;
      U t=L[3]; while(t){int b=__builtin_ctz(t);t&=t-1; if(deg[b]>mx3)mx3=deg[b]; if(deg[b]>4){bad3++; printf("N3 deg %d: root %d %s",deg[b],r,s);} }
      t=L[2]; while(t){int b=__builtin_ctz(t);t&=t-1; if(deg[b]>=5){ hi2++; int sv=__builtin_popcount(adj[b]&L[2]), dv=__builtin_popcount(adj[b]&L[3]);
        if(ind && !(sv==2&&dv==2)){bad2++; printf("N2 deg %d s %d d %d: root %d %s",deg[b],sv,dv,r,s);} } } } }
  printf("rooted (L<=6, nonroot deg>=3): %ld, with deg-3 independent: %ld, max N3 deg %d, N3 fails %ld, N2 deg>=5 seen %ld, N2 fails %ld\n",cnt,indep,mx3,bad3,hi2,bad2); }
