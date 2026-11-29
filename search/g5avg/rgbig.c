// RH(a) on edge lists ("n m" + edges, n <= 4096): D = ceil(avgdeg); every x with deg(x) >= D must start an induced path on D+1 vertices.
// DFS with early exit; forbidden set kept as a mark counter array.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
int n,m,*deg,**nb,*mark,D,found; long nodes;
void dfs(int v,int len){ if(found) return; if(len>=D+1){found=1;return;} if(++nodes>50000000){found=-1;return;}
  // v is current end; neighbours of earlier path vertices are marked (mark>0); v itself marked
  for(int i=0;i<deg[v];i++){int w=nb[v][i]; if(mark[w]) continue;
    // w's neighbours other than v must not be on path: path vertices are marked with value>=1000
    int ok=1; for(int j=0;j<deg[w];j++){int y=nb[w][j]; if(y!=v && mark[y]>=1000){ok=0;break;}} if(!ok) continue;
    mark[w]+=1000; dfs(w,len+1); mark[w]-=1000; if(found) return; } }
int main(){ while(scanf("%d %d",&n,&m)==2){ int *ea=malloc(8*m); deg=calloc(n,4);
    for(int e=0;e<m;e++){scanf("%d %d",&ea[2*e],&ea[2*e+1]); deg[ea[2*e]]++; deg[ea[2*e+1]]++;}
    nb=malloc(n*sizeof(int*)); int *f=calloc(n,4); for(int i=0;i<n;i++) nb[i]=malloc(4*deg[i]+4);
    for(int e=0;e<m;e++){int a=ea[2*e],b=ea[2*e+1]; nb[a][f[a]++]=b; nb[b][f[b]++]=a;}
    D=(int)ceil(2.0*m/(n-1)+1-1e-12)-1; /* RG+: need L(x) >= 2m/(n-1)+1, i.e. >= floor(2m/(n-1))+2 = D+1 with this D */ mark=calloc(n,4); int fails=0,chk=0,unk=0;
    for(int x=0;x<n;x++){ chk++; found=0; nodes=0; memset(mark,0,4*n); mark[x]=1000; dfs(x,1); if(found==0){fails++; printf("  FAIL x=%d deg %d\n",x,deg[x]);} if(found<0) unk++; }
    printf("n %d m %d avgdeg %.3f RG+ target L >= %d+1 checked %d fail %d undecided %d\n",n,m,2.0*m/n,D,chk,fails,unk); fflush(stdout); } }
