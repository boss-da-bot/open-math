#include <stdio.h>
#include <string.h>
typedef unsigned long long U;
int n; U adj[64];
int alpha(U m){ if(!m) return 0; int v=__builtin_ctzll(m); int a=alpha(m&~(1ull<<v)); int b=1+alpha(m&~(1ull<<v)&~adj[v]); return a>b?a:b;}
int best,target; long nodes;
void dfs(int v,U inpath,U forb,int len){
  nodes++; if(len>best)best=len; if(best>=target) return;
  U c=adj[v]&~inpath&~forb;
  while(c){int w=__builtin_ctzll(c); c&=c-1; dfs(w,inpath|(1ull<<w),forb|adj[v]|(1ull<<v),len+1); if(best>=target)return;}
}
int main(int argc,char**argv){ char s[4096];
  while(fgets(s,4096,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1ull<<j;adj[j]|=1ull<<i;} }
    int r=99,dm=0;
    for(int s0=0;s0<n;s0++){ U seen=1ull<<s0,fr=seen; int d=0; while(1){U nf=0,m=fr; while(m){int b=__builtin_ctzll(m);m&=m-1;nf|=adj[b];} nf&=~seen; if(!nf)break; seen|=nf; fr=nf; d++;} if(d<r)r=d; if(d>dm)dm=d;}
    int sa=0; for(int v=0;v<n;v++) sa+=alpha(adj[v]);
    double l=(double)sa/n; target=99; best=0; nodes=0;
    for(int v=0;v<n;v++) dfs(v,1ull<<v,0,1);
    printf("n=%d r=%d diam=%d l=%f path=%d  r+l=%f %s\n",n,r,dm,l,best,r+l, (r+l>best+1e-9)?"COUNTEREXAMPLE":"ok");
  }
}
