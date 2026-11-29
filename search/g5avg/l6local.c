// Local versions of the l = 6 lemmas, testable on all rooted graphs with non-root degrees >= 2 and L(r) <= 6.
// TA: y at depth 3 with deg >= 5  => some non-root vertex of degree <= 2 within distance 2 of y.
// TB: w at depth 2 with deg >= 5  => (s,d) = (2,2) with both children of degree 3, or some non-root vertex of
//     degree <= 2 within distance 2 of w, or two adjacent non-root degree-3 vertices within distance 2 of w.
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best) best=len; if(best>6) return; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
U ball(int v,int d){ U s=1u<<v,f=s; for(int i=0;i<d;i++){U nf=0,m=f; while(m){int x=__builtin_ctz(m);m&=m-1;nf|=adj[x];} f=nf&~s; s|=nf;} return s; }
int main(){ char s[256]; long ta=0,tb=0,fa=0,fb=0,tbstrict=0;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int deg[32],low=0,lv=-1; for(int a=0;a<n;a++){deg[a]=__builtin_popcount(adj[a]); if(deg[a]<2){low++; lv=a;}} if(low>1) continue;
    for(int r=0;r<n;r++){ if(low==1 && r!=lv) continue; best=0; dfs(r,1u<<r,0,1); if(best>6) continue;
      U L[12]; L[0]=1u<<r; U seen=L[0]; int k=0; while(L[k]){U nf=0,mm=L[k]; while(mm){int b=__builtin_ctz(mm);mm&=mm-1;nf|=adj[b];} nf&=~seen; seen|=nf; L[++k]=nf;}
      U lowset=0,d3=0; for(int a=0;a<n;a++) if(a!=r){ if(deg[a]<=2) lowset|=1u<<a; if(deg[a]==3) d3|=1u<<a; }
      U t=L[3]; while(t){int y=__builtin_ctz(t);t&=t-1; if(deg[y]>=5){ ta++; if(!(ball(y,2)&lowset)){fa++; printf("TA fail root %d y %d %s",r,y,s);} } }
      t=L[2]; while(t){int w=__builtin_ctz(t);t&=t-1; if(deg[w]>=5){ tb++; U B=ball(w,2); int esc=(B&lowset)!=0;
          U m=B&d3; while(m){int a=__builtin_ctz(m);m&=m-1; if(adj[a]&d3) esc=1;}
          int sv=__builtin_popcount(adj[w]&L[2]), dv=__builtin_popcount(adj[w]&L[3]); int ok=(sv==2&&dv==2);
          if(ok){U c=adj[w]&L[3]; while(c){int z=__builtin_ctz(c);c&=c-1; if(deg[z]!=3) ok=0;}}
          if(!esc) tbstrict++; if(!ok&&!esc){fb++; printf("TB fail root %d w %d s %d d %d %s",r,w,sv,dv,s);} } } } }
  printf("TA premises %ld fails %ld | TB premises %ld (no escape %ld) fails %ld\n",ta,fa,tb,tbstrict,fb); }
