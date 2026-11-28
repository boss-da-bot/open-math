// Is the gameH4 hypothesis set realizable without rad >= 4? For connected C4-free graphs with no induced P8,
// look for v with 4 pairwise non-adjacent neighbours u (a(u) >= 2), e = ecc(v) >= 4, a farthest x, a
// neighbour p of v with d(p,x) = e-1 and ecc(p) >= 4. Prints such graphs with their radius.
#include <stdio.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int n; static u64 adj[64]; static int best;
static void ext(int last,int len,u64 blocked){ if(len>best)best=len; if(best>=8)return;
  u64 nb=blocked|adj[last]; u64 m=adj[last]&~blocked; while(m){int w=__builtin_ctzll(m); m&=m-1; ext(w,len+1,nb|(1ULL<<w)); if(best>=8)return;} }
int main(){ char s[4096]; long cnt=0,hit=0; int D[64][64];
  while(fgets(s,sizeof s,stdin)){ char*p=s; n=*p++-63; memset(adj,0,sizeof adj); int k=6,x=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(k==6){x=*p++-63;k=0;} if(x&(32>>k)){adj[i]|=1ULL<<j;adj[j]|=1ULL<<i;} k++; }
    cnt++;
    int ecc[64], rad=99;
    for(int v=0;v<n;v++){ for(int w=0;w<n;w++)D[v][w]=-1; D[v][v]=0; int q[64],h=0,t=0; q[t++]=v;
      while(h<t){int a=q[h++]; for(u64 m=adj[a];m;m&=m-1){int b=__builtin_ctzll(m); if(D[v][b]<0){D[v][b]=D[v][a]+1;q[t++]=b;}}}
      ecc[v]=0; for(int w=0;w<n;w++) if(D[v][w]>ecc[v]) ecc[v]=D[v][w]; if(ecc[v]<rad) rad=ecc[v]; }
    int found=0;
    for(int v=0;v<n && !found;v++){ if(ecc[v]<4) continue;
      int a[64]; // a(u) = deg - t
      int N2[64],m2=0;
      for(u64 m=adj[v];m;m&=m-1){int u=__builtin_ctzll(m); int d=__builtin_popcountll(adj[u]); int tt=0;
        for(u64 mm=adj[u];mm;mm&=mm-1){int w=__builtin_ctzll(mm); tt+=__builtin_popcountll(adj[w]&adj[u]);} tt/=2; if(d-tt>=2) N2[m2++]=u; }
      int e=0; for(int i=0;i<m2;i++)for(int j=i+1;j<m2;j++) if(adj[N2[i]]>>N2[j]&1) e++;
      if(m2-e<4) continue;
      for(int xx=0;xx<n && !found;xx++){ if(D[v][xx]!=ecc[v]) continue;
        for(u64 m=adj[v];m;m&=m-1){int pp=__builtin_ctzll(m); if(D[pp][xx]==ecc[v]-1 && ecc[pp]>=4){found=1;break;}} } }
    if(!found) continue;
    best=0; for(int v=0;v<n&&best<8;v++) ext(v,1,1ULL<<v);
    if(best>=8) continue;
    hit++; s[strcspn(s,"\n")]=0; printf("%s n=%d rad=%d\n",s,n,rad); fflush(stdout);
  }
  fprintf(stderr,"checked %ld hits %ld\n",cnt,hit); return 0; }
