// Weighted counting test for G5 (girth>=5, min degree>=2, cyclic).
// Path P = v1..vk, weight w(P) = deg(v1)^g * prod_{i=2}^{k} (deg(v_i)-1)^b  (end included).
// Provable local step: ext(P) >= deg(vk) - 1 - (k-3) for k >= 3.
// Averaged claim CW(b,g): for every 4 <= k <= K-1 (K = ceil(avgdeg+2)):  sum_P w(P) (deg(vk) - k + 2) > 0.
// b = 0, g = 0 is the refuted unweighted claim. Report, per (b,g), #violating graphs and the worst ratio
// R = sum w (d-k+2) / sum w (d-1).
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned int U; int n; U adj[32]; int deg[32]; int K;
#define NB 16
int nb; double B[NB],Gm[NB]; double num[NB][34],den[NB][34]; double lw[NB][34]; // lw = log weight along stack
void dfs(int v,U inpath,U forb,int len){
  for(int i=0;i<nb;i++){ double w=exp(lw[i][len]); num[i][len]+=w*(deg[v]-len+2); den[i][len]+=w*(deg[v]-1); }
  if(len>=K) return;
  U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1;
    for(int i=0;i<nb;i++) lw[i][len+1]=lw[i][len]+B[i]*log(deg[w]-1.0);
    dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(int argc,char**argv){ nb=(argc-1)/2; for(int i=0;i<nb;i++){B[i]=atof(argv[1+2*i]);Gm[i]=atof(argv[2+2*i]);}
  char s[256]; long bad[NB]={0}; double worst[NB]; char ws[NB][256]; long cnt=0; for(int i=0;i<nb;i++) worst[i]=99;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int m2=0; for(int a=0;a<n;a++){deg[a]=__builtin_popcount(adj[a]); m2+=deg[a];} if(m2/2<n) continue;
    double ad=(double)m2/n; K=(int)ceil(ad+2-1e-9); cnt++;
    memset(num,0,sizeof num); memset(den,0,sizeof den);
    for(int v=0;v<n;v++){ for(int i=0;i<nb;i++) lw[i][1]=Gm[i]*log((double)deg[v]) + B[i]*log(deg[v]-1.0); dfs(v,1u<<v,0,1);} 
    for(int i=0;i<nb;i++){ double r=99; for(int k=4;k<=K-1;k++){ if(den[i][k]<=0){r=-99;break;} double q=num[i][k]/den[i][k]; if(q<r) r=q; }
      if(r<=1e-12) bad[i]++; if(r<worst[i]){worst[i]=r; strcpy(ws[i],s);} } }
  for(int i=0;i<nb;i++) printf("b %.2f g %.2f graphs %ld bad %ld worst R %.4f %s",B[i],Gm[i],cnt,bad[i],worst[i],ws[i]); }
