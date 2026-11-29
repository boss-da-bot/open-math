// Checks the paper proofs for RG+ at L(r) = 4 and 5 (rooted girth-5 graphs, non-root degrees >= 2):
//  L=4: 2m = 3(n-1) - |N1| exactly;   L=5: ecc(r) <= 3 and 2m <= 4(n-1) - |N1| - |A|, A = N3 vertices with an N3 neighbour.
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best) best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; long c4=0,c5=0,b4=0,b5=0; int mn5=999;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int m2=0,low=0,lv=-1; for(int a=0;a<n;a++){int d=__builtin_popcount(adj[a]); m2+=d; if(d<2){low++; lv=a;}} if(low>1||n<2) continue;
    for(int r=0;r<n;r++){ if(low==1 && r!=lv) continue; best=0; dfs(r,1u<<r,0,1); if(best!=4 && best!=5) continue;
      U L[8]; L[0]=1u<<r; U seen=L[0]; int k=0; while(L[k]){U nf=0,mm=L[k]; while(mm){int b=__builtin_ctz(mm);mm&=mm-1;nf|=adj[b];} nf&=~seen; seen|=nf; L[++k]=nf;}
      int N1=__builtin_popcount(L[1]);
      if(best==4){ c4++; if(m2!=3*(n-1)-N1){b4++; printf("L4 FAIL %s",s);} }
      else { c5++; int A=0; if(k-1>3){b5++; printf("L5 ecc FAIL %s",s); continue;}
        U t=L[3]; while(t){int b=__builtin_ctz(t);t&=t-1; if(adj[b]&L[3]) A++;}
        int sl=4*(n-1)-N1-A-m2; if(sl<mn5) mn5=sl; if(sl<0){b5++; printf("L5 FAIL %s",s);} } } }
  printf("L=4 rooted %ld fails %ld | L=5 rooted %ld fails %ld min slack %d\n",c4,b4,c5,b5,mn5); }
