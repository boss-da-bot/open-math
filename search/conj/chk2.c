// Reads graph6 (n<=62) from stdin. For C4-free connected graphs checks:
// (D) delta>=2, G!=K3 -> path >= 2delta-1 ; (Dr) path >= 2rad+delta-3 ; (S) rad>=2 -> path >= 2rad-3+l ;
// (W) path >= rad + l. l = (2e-3T)/n (valid for C4-free). Prints violators with tag. Summary at end to stderr.
#include <stdio.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int n; static u64 adj[64]; static int best, target;
static void ext(int last,int len,u64 blocked){
  if(len>best)best=len; if(best>=target)return;
  u64 nb=blocked|adj[last]; u64 m=adj[last]&~blocked;
  while(m){int w=__builtin_ctzll(m); m&=m-1; ext(w,len+1,nb|(1ULL<<w)); if(best>=target)return;}
}
int main(){
  char s[4096]; long cnt=0,bad=0;
  while(fgets(s,sizeof s,stdin)){
    char*p=s; n=*p++-63; memset(adj,0,sizeof adj);
    int k=6,x=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(k==6){x=*p++-63;k=0;} if(x&(32>>k)){adj[i]|=1ULL<<j;adj[j]|=1ULL<<i;} k++; }
    cnt++;
    int e=0,T=0,delta=99;
    for(int i=0;i<n;i++){int d=__builtin_popcountll(adj[i]); e+=d; if(d<delta)delta=d;
      for(int j=i+1;j<n;j++) if(adj[i]>>j&1) T+=__builtin_popcountll(adj[i]&adj[j]&~((2ULL<<j)-1));}
    e/=2; int sA=2*e-3*T;
    int rad=99,diam=0;
    for(int v=0;v<n;v++){u64 seen=1ULL<<v,fr=seen;int ec=0; while(seen!=((n==64)?~0ULL:((1ULL<<n)-1))){u64 nf=0; for(u64 m=fr;m;m&=m-1)nf|=adj[__builtin_ctzll(m)]; nf&=~seen; if(!nf){ec=99;break;} seen|=nf; fr=nf; ec++;} if(ec<rad)rad=ec; if(ec>diam)diam=ec;}
    // targets (integers): path >= ceil-ish
    int tD = (delta>=2 && !(n==3&&e==3)) ? 2*delta-1 : 0;
    int tDr = 2*rad+delta-3;
    int tS=0; if(rad>=2){ // path >= 2rad-3 + sA/n
      tS = 2*rad-3 + (sA + n-1)/n; }
    int tW = rad + (sA+n-1)/n;
    int tA=(diam>=4 && diam<99 && sA>3*n)?8:0;
    target=tD; if(tA>target)target=tA; if(tDr>target)target=tDr; if(tS>target)target=tS; if(tW>target)target=tW;
    best=0; for(int v=0;v<n && best<target;v++) ext(v,1,(1ULL<<v)|0);
    if(best<target){ s[strcspn(s,"\n")]=0;
      printf("%s n=%d e=%d T=%d sA=%d rad=%d delta=%d path=%d%s%s%s%s%s\n",s,n,e,T,sA,rad,delta,best,
        best<tD?" D":"",best<tDr?" Dr":"",best<tS?" S":"",best<tW?" W133":"",best<tA?" A":""); bad++; fflush(stdout);}
  }
  fprintf(stderr,"checked %ld violators %ld\n",cnt,bad); return 0;
}
