/* Referee check (REVIEW.md). Reads graph6 from stdin (girth>=5 graphs from geng -ctf).
   For every root r with all other degrees >= 2:
     (1) RG+: 2m <= (L(r)-1)(n-1), and record min slack per L; also ecc(r)<=2 subset (E2-RG+).
   For every vertex c and every induced path P from c with L0 vertices:
     (2) single extension: deg(c) >= L0-1  => some z in N(c) extends P at c.
     (3) double extension (any eccentricity): deg(c) >= L0-1 and all nbrs of c deg >= L0
         => exist z in N(c), y in N(z)-c with y z c P induced.
   Graph-level (min degree >= 2, has a cycle): (4) G5: longest induced path >= avgdeg + 2. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned int u32;
static int n; static u32 adj[32]; static int deg[32];
static long long cnt_root=0, cnt_e2=0, fail_rg=0, fail_e2=0, fail_single=0, fail_double=0, nd_paths=0, fail_g5=0, graphs=0;
static int best; /* longest induced path from root */
static int minslack[33], minslack_e2[33];
static int cur_c, cur_e2; static long long nd_far=0;
static void dfs(int last, u32 path, u32 blocked, int len){
  /* blocked = path U N(path minus last) */
  if(len>best) best=len;
  /* extension checks with root cur_c, path as set */
  {
    int L0=len, c=cur_c;
    if(L0>=3){
      /* single extension at c: z in N(c) not on path, z not adjacent to path except c */
      u32 others = path & ~(1u<<c);
      u32 nbrOthers=0; for(int v=0;v<n;v++) if(others>>v&1) nbrOthers|=adj[v];
      if(deg[c]>=L0-1){
        u32 cand = adj[c] & ~path & ~nbrOthers;
        if(!cand) fail_single++;
      }
      int ok=1; if(deg[c]<L0-1) ok=0;
      for(int v=0;v<n&&ok;v++) if(adj[c]>>v&1) if(deg[v]<L0) ok=0;
      if(ok){
        nd_paths++; if(cur_e2>2) nd_far++;
        u32 cand = adj[c] & ~path & ~nbrOthers; int found=0;
        u32 nbrPath = nbrOthers | adj[c];
        for(int z=0;z<n&&!found;z++) if(cand>>z&1){
          u32 ys = adj[z] & ~(1u<<c) & ~path & ~nbrPath;
          if(ys) found=1;
        }
        if(!found){ fail_double++; }
      }
    }
  }
  u32 cand = adj[last] & ~blocked;
  for(int v=0;v<n;v++) if(cand>>v&1){
    dfs(v, path|(1u<<v), blocked|adj[last]|(1u<<v), len+1);
  }
}
int main(int argc,char**argv){
  char line[256];
  for(int i=0;i<33;i++){minslack[i]=1<<30;minslack_e2[i]=1<<30;}
  while(fgets(line,sizeof line,stdin)){
    char*s=line; n=s[0]-63; s++;
    memset(adj,0,sizeof adj);
    int k=0, bit=0, val=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){
      if(bit==0){ val=s[k++]-63; bit=6; }
      bit--; if(val>>bit&1){ adj[i]|=1u<<j; adj[j]|=1u<<i; }
    }
    int m2=0, mind=99; for(int i=0;i<n;i++){deg[i]=__builtin_popcount(adj[i]); m2+=deg[i]; if(deg[i]<mind)mind=deg[i];}
    graphs++;
    int ones=0; for(int i=0;i<n;i++) if(deg[i]<2) ones++;
    int glong=0;
    for(int r=0;r<n;r++){
      { u32 seen=1u<<r, fr=1u<<r; int e=0; while(1){ u32 nf=0; for(int v=0;v<n;v++) if(fr>>v&1) nf|=adj[v]; nf&=~seen; if(!nf)break; seen|=nf; fr=nf; e++; } cur_e2=e; }
      cur_c=r; best=0;
      dfs(r, 1u<<r, 1u<<r, 1);
      if(best>glong) glong=best;
      int okroot = (ones==0) || (ones==1 && deg[r]<2);
      if(!okroot || n<2) continue;
      /* ecc */
      u32 seen=1u<<r, fr=1u<<r; int ecc=0;
      while(1){ u32 nf=0; for(int v=0;v<n;v++) if(fr>>v&1) nf|=adj[v]; nf&=~seen; if(!nf)break; seen|=nf; fr=nf; ecc++; }
      cnt_root++;
      int slack=(best-1)*(n-1)-m2;
      if(slack<minslack[best]) minslack[best]=slack;
      if(slack<0){ fail_rg++; if(fail_rg<5) fprintf(stderr,"RG fail: %s root %d L %d\n",line,r,best); }
      if(ecc<=2){ cnt_e2++; if(slack<minslack_e2[best]) minslack_e2[best]=slack; if(slack<0) fail_e2++; }
    }
    if(mind>=2){ /* G5: longest induced path (vertices) >= avgdeg+2 ; m2/n + 2 */
      if((long long)glong*n < (long long)m2 + 2LL*n){ fail_g5++; fprintf(stderr,"G5 fail %s",line); }
    }
  }
  printf("graphs %lld roots %lld (ecc<=2: %lld)\n",graphs,cnt_root,cnt_e2);
  printf("RG+ failures %lld, E2 failures %lld\n",fail_rg,fail_e2);
  printf("double-ext premises at ecc>=3 roots: %lld\n",nd_far); printf("single-ext failures %lld, double-ext premises %lld failures %lld, G5 failures %lld\n",fail_single,nd_paths,fail_double,fail_g5);
  for(int L=2;L<=32;L++) if(minslack[L]<(1<<30)) printf("L=%d min slack (L-1)(n-1)-2m = %d (E2 roots: %d)\n",L,minslack[L],minslack_e2[L]<(1<<30)?minslack_e2[L]:-999);
  return 0;
}
