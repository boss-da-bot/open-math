// candidate average-type lemmas on C4-free connected graphs (graph6 input, n<=32)
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int alpha(U m){ if(!m) return 0; int v=__builtin_ctz(m); U r=m&~(1u<<v); int a=alpha(r); int b=1+alpha(r&~adj[v]); return a>b?a:b; }
int main(){ char s[256]; long cnt=0; double m1=99,m2=99,m3=99,m4=99,m5=99,m6=99; 
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int r=99,dm=0; double sl=0,sd=0;
    for(int a=0;a<n;a++){ U seen=1u<<a,fr=seen; int d=0; while(1){U nf=0,m=fr; while(m){int b=__builtin_ctz(m);m&=m-1;nf|=adj[b];} nf&=~seen; if(!nf)break; seen|=nf; fr=nf; d++;} if(d<r)r=d; if(d>dm)dm=d; sl+=alpha(adj[a]); sd+=__builtin_popcount(adj[a]); }
    double l=sl/n, ad=sd/n;
    // degeneracy
    U alive=(n==32)?~0u:((1u<<n)-1); int k=0; while(alive){ int mv=-1,md=99; U t=alive; while(t){int v=__builtin_ctz(t);t&=t-1; int dg=__builtin_popcount(adj[v]&alive); if(dg<md){md=dg;mv=v;}} if(md>k)k=md; alive&=~(1u<<mv);} 
    best=0; for(int v=0;v<n;v++) dfs(v,1u<<v,0,1); cnt++;
    double t1=best-(r+ad), t2=best-(r+l), t3=best-(ad+1), t4=best-(l+2), t5=best-(2*l-1), t6=best-(r+k);
    if(t1<m1){m1=t1;printf("E1 path>=rad+avgdeg slack %.3f r%d ad%.2f path%d %s",t1,r,ad,best,s);}
    if(t2<m2){m2=t2;printf("E2 133 slack %.3f %s",t2,s);}
    if(t3<m3){m3=t3;printf("E3 path>=avgdeg+1 slack %.3f ad%.2f path%d %s",t3,ad,best,s);}
    if(t4<m4){m4=t4;printf("E4 path>=l+2 slack %.3f l%.2f path%d %s",t4,l,best,s);}
    if(t5<m5){m5=t5;printf("E5 path>=2l-1 slack %.3f l%.2f path%d %s",t5,l,best,s);}
    if(t6<m6){m6=t6;printf("E6 path>=rad+degen slack %.3f r%d k%d path%d %s",t6,r,k,best,s);}
  }
  printf("graphs %ld minslack E1 %.3f E2 %.3f E3 %.3f E4 %.3f E5 %.3f E6 %.3f\n",cnt,m1,m2,m3,m4,m5,m6); }
