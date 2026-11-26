// Exhaustive checker for WOWII 40, 61, 133, 189, 199 on graph6 input (n<=16).
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned int U;
static int n; static U adj[16]; static U full;
static U *bysize[17]; static int nby[17];
static void prep(int N){ for(int k=0;k<=N;k++){nby[k]=0; free(bysize[k]); bysize[k]=malloc(sizeof(U)*(1u<<N));}
  for(U s=0;s<(1u<<N);s++){int k=__builtin_popcount(s); bysize[k][nby[k]++]=s;} }
static int ncomp(U m){int c=0; while(m){U seen=m&-m,fr=seen; while(fr){U nf=0,t=fr; while(t){int b=__builtin_ctz(t);t&=t-1;nf|=adj[b];} nf&=m&~seen; seen|=nf; fr=nf;} m&=~seen; c++;} return c;}
static int nedges(U m){int e=0; U t=m; while(t){int b=__builtin_ctz(t);t&=t-1;e+=__builtin_popcount(adj[b]&m);} return e/2;}
static int isforest(U m){ return nedges(m)==__builtin_popcount(m)-ncomp(m);}
static int istree(U m){ return m && ncomp(m)==1 && nedges(m)==__builtin_popcount(m)-1;}
static int isbip(U m){ U col0=0,col1=0, rest=m; while(rest){U s=rest&-rest; col0|=s; U fr=s,seen=s; int side=0;
   while(fr){U nf=0,t=fr; while(t){int b=__builtin_ctz(t);t&=t-1;nf|=adj[b];} nf&=m; 
     U other= side? col0:col1, same= side?col1:col0; (void)same;
     if(nf & (side?col1:col0)) return 0; nf&=~seen; if(side) col0|=nf; else col1|=nf; seen|=nf; fr=nf; side^=1;}
   rest&=~seen;} return 1;}
static int maxsize(int (*pred)(U)){ for(int k=n;k>=0;k--) for(int i=0;i<nby[k];i++) if(pred(bysize[k][i])) return k; return 0;}
static int alphaM(U m){ if(!m) return 0; int v=__builtin_ctz(m); int a=alphaM(m&~(1u<<v)); int b=1+alphaM(m&~(1u<<v)&~adj[v]); return a>b?a:b;}
static unsigned char dp[1<<16][16];
static int pathcover(void){ // min number of paths; DP over masks storing min paths with path ending at v
  static unsigned char f[1<<16][16];
  for(U m=0;m<(1u<<n);m++) for(int v=0;v<n;v++) f[m][v]=99;
  for(int v=0;v<n;v++) f[1u<<v][v]=1;
  for(U m=1;m<(1u<<n);m++) for(int v=0;v<n;v++){ int c=f[m][v]; if(c>=99) continue; U rest=full&~m;
    while(rest){int u=__builtin_ctz(rest); rest&=rest-1; int cc=c+!((adj[v]>>u)&1); if(cc<f[m|(1u<<u)][u]) f[m|(1u<<u)][u]=cc;}}
  int b=99; for(int v=0;v<n;v++) if(f[full][v]<b) b=f[full][v]; return b;}
static U hp[1<<16];
static int hampath2(void){ hp[0]=0; for(U m=1;m<(1u<<n);m++) hp[m]=0; for(int v=0;v<n;v++) hp[1u<<v]=1u<<v;
  for(U m=1;m<(1u<<n);m++){ U e=hp[m]; if(!e) continue; U rest=full&~m; while(rest){int u=__builtin_ctz(rest); rest&=rest-1; if(adj[u]&e) hp[m|(1u<<u)]|=1u<<u;}}
  return hp[full]!=0;}
static int hampath(void){ // dp[m][v] reachable
  for(U m=0;m<(1u<<n);m++) memset(dp[m],0,n);
  for(int v=0;v<n;v++) dp[1u<<v][v]=1;
  for(U m=1;m<(1u<<n);m++) for(int v=0;v<n;v++) if(dp[m][v]){ U nb=adj[v]&~m; while(nb){int u=__builtin_ctz(nb); nb&=nb-1; dp[m|(1u<<u)][u]=1;}}
  for(int v=0;v<n;v++) if(dp[full][v]) return 1; return 0;}
static int kappa(void){ int best=n-1; for(int k=0;k<n-1;k++){ for(int i=0;i<nby[k];i++){ U S=bysize[k][i]; if(ncomp(full&~S)>1) return k;} } return best;}
static int cmpd(const void*a,const void*b){return *(int*)b-*(int*)a;}
static int residue(void){ int d[16],m=n; for(int i=0;i<n;i++) d[i]=__builtin_popcount(adj[i]);
  qsort(d,m,sizeof(int),cmpd); while(m>0 && d[0]>0){ int k=d[0]; for(int i=1;i<=k;i++) d[i]--; for(int i=0;i<m-1;i++) d[i]=d[i+1]; m--; qsort(d,m,sizeof(int),cmpd);} return m;}
static int ipbest; static void dfs(int v,U in,U forb,int len){ if(len>ipbest) ipbest=len; U c=adj[v]&~in&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,in|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(int argc,char**argv){ char s[256]; long cnt=0, fails[5]={0}; int curN=-1; const char*names[5]={"40","61","133","189","199"};
  int do40=argc>1 && atoi(argv[1]);
  while(fgets(s,256,stdin)){ n=s[0]-63; if(n!=curN){prep(n);curN=n;} full=(1u<<n)-1; memset(adj,0,sizeof adj);
    int bit=0,x=0; char*p=s+1; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    cnt++;
    int D[16][16]; int ecc[16],r=99,dm=0;
    for(int s0=0;s0<n;s0++){ for(int i=0;i<n;i++)D[s0][i]=-1; D[s0][s0]=0; U seen=1u<<s0,fr=seen; int d=0; while(1){U nf=0,t=fr; while(t){int b=__builtin_ctz(t);t&=t-1;nf|=adj[b];} nf&=~seen; if(!nf)break; d++; U t2=nf; while(t2){int b=__builtin_ctz(t2);t2&=t2-1;D[s0][b]=d;} seen|=nf; fr=nf;} ecc[s0]=d; if(d<r)r=d; if(d>dm)dm=d;}
    int forest=maxsize(isforest);
    // 61
    int res=residue(); if(res+(dm+2)/3>forest){fails[1]++; printf("CEX61 %s",s);}
    // 40
    int pcn= do40? pathcover() : (hampath2()?1:2);
    if(do40){ int b=maxsize(isbip); if((pcn+b+1+1)/2>forest){fails[0]++; printf("CEX40 %s",s);} }
    // 133
    { int sa=0; for(int v=0;v<n;v++) sa+=alphaM(adj[v]); double l=(double)sa/n; int c4=0;
      for(int a=0;a<n&&!c4;a++)for(int b=a+1;b<n;b++) if(__builtin_popcount(adj[a]&adj[b])>=2){c4=1;break;}
      double need = r + (c4?1.0:l); if(need > n+1e-9 || need>r+1+1e-9){ ipbest=0; for(int v=0;v<n;v++) dfs(v,1u<<v,0,1);
        if(need>ipbest+1e-9){fails[2]++; printf("CEX133 %s",s);} } }
    if(pcn>1){
      // 189
      int de[16],mx=0; for(int v=0;v<n;v++){de[v]=0; for(int w=0;w<n;w++) if(D[v][w]%2==0) de[v]++; if(de[v]>mx)mx=de[v];}
      int dg[16]; for(int v=0;v<n;v++) dg[v]=__builtin_popcount(adj[v]); qsort(dg,n,sizeof(int),cmpd); int sig=dg[n-2];
      if(mx<=1+sig){fails[3]++; printf("CEX189 %s",s);}
      // 199
      int k=kappa(); int tree=maxsize(istree); if(tree-2<=k){fails[4]++; printf("CEX199 %s",s);}
    }
  }
  fprintf(stderr,"graphs %ld fails 40:%ld 61:%ld 133:%ld 189:%ld 199:%ld\n",cnt,fails[0],fails[1],fails[2],fails[3],fails[4]);
}
