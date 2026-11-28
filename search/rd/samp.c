// random two-ended (and one-ended) greedy from random geodesics; min slack vs dist+delta
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 512
int n,deg[MX],nb[MX][MX],D[MX][MX],dl=1<<30,dm=0; char inP[MX]; int cntB[MX]; // cntB[v] = # path vertices adjacent to v
int path[2*MX],hd,tl;
void add(int v){inP[v]=1; for(int k=0;k<deg[v];k++) cntB[nb[v][k]]++;}
int cand(int e,int*out){ int c=0; for(int k=0;k<deg[e];k++){int w=nb[e][k]; if(inP[w])continue; if(cntB[w]!=1)continue; out[c++]=w;} return c; }
int main(int argc,char**argv){ int iters=atoi(argv[1]); int two=atoi(argv[2]); srand(12345); int m; scanf("%d %d",&n,&m);
  for(int i=0;i<m;i++){int a,b;scanf("%d %d",&a,&b); nb[a][deg[a]++]=b; nb[b][deg[b]++]=a;}
  for(int s=0;s<n;s++){ for(int i=0;i<n;i++)D[s][i]=-1; int q[MX],h=0,t=0; D[s][s]=0;q[t++]=s; while(h<t){int x=q[h++]; for(int k=0;k<deg[x];k++){int y=nb[x][k]; if(D[s][y]<0){D[s][y]=D[s][x]+1;q[t++]=y;}}} for(int i=0;i<n;i++) if(D[s][i]>dm)dm=D[s][i]; if(deg[s]<dl)dl=deg[s]; }
  int msAny=99, msDiam=99; int buf[MX];
  for(int it=0;it<iters;it++){ int x=rand()%n,y=rand()%n; if(D[x][y]<2) continue; if(it%2==0){ // force diametral sometimes
        int tries=0; while(D[x][y]!=dm && tries<1000){x=rand()%n;y=rand()%n;tries++;} if(D[x][y]!=dm) continue; }
    memset(inP,0,n); memset(cntB,0,sizeof(int)*n);
    // random geodesic x->y
    int g[MX],L=0,v=x; g[L++]=v; while(v!=y){ int c=0; for(int k=0;k<deg[v];k++){int w=nb[v][k]; if(D[w][y]==D[v][y]-1) buf[c++]=w;} v=buf[rand()%c]; g[L++]=v; }
    for(int i=0;i<L;i++) add(g[i]);
    int a=x,b=y,len=L;
    while(1){ int ca=two?cand(a,buf):0; int cb; int bufb[MX]; cb=cand(b,bufb); // note cntB[w]==1 means only adjacent to the end
      if(!ca&&!cb)break; int pick=rand()%(ca+cb); if(pick<ca){int w=buf[pick]; add(w); a=w;} else {int w=bufb[pick-ca]; add(w); b=w;} len++; }
    int sl=len-(D[x][y]+dl); if(sl<msAny){msAny=sl;} if(D[x][y]==dm && sl<msDiam) msDiam=sl; }
  printf("n %d delta %d diam %d two %d : minslack any-geo %d diam-geo %d (ceil(delta/2)-delta = %d)\n",n,dl,dm,two,msAny,msDiam,(dl+1)/2-dl); }
