// rad-2 C4-free graphs: test path >= 4 + 2 e2/n (e2 = edges outside N[c]) for best and worst centre c; also l <= 2 + 2e2/n check
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best)best=len; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int alpha(U m){ if(!m) return 0; int v=__builtin_ctz(m); U r=m&~(1u<<v); int a=alpha(r); int b=1+alpha(r&~adj[v]); return a>b?a:b; }
int main(){ char s[256]; long cnt=0; double mb=99,mw=99,ml=99,mg=99; char eb[256]="",ew[256]="",el[256]="";
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int ecc[32],r=99; double sl=0;
    for(int a=0;a<n;a++){ U seen=1u<<a,fr=seen; int d=0; while(1){U nf=0,m=fr; while(m){int b=__builtin_ctz(m);m&=m-1;nf|=adj[b];} nf&=~seen; if(!nf)break; seen|=nf; fr=nf; d++;} ecc[a]=d; if(d<r)r=d; sl+=alpha(adj[a]); }
    if(r!=2) continue; cnt++;
    double l=sl/n; best=0; for(int v=0;v<n;v++) dfs(v,1u<<v,0,1);
    double lo=99,hi=-99;
    for(int c=0;c<n;c++) if(ecc[c]==2){ U out=((n==32)?~0u:((1u<<n)-1))&~adj[c]&~(1u<<c); int e2=0; U m=out; while(m){int b=__builtin_ctz(m);m&=m-1; e2+=__builtin_popcount(adj[b]&out);} e2/=2; double q=2.0*e2/n; if(q<lo)lo=q; if(q>hi)hi=q; }
    double tb=best-4-lo, tw=best-4-hi, tl=2+lo-l;
    if(tb<mb){mb=tb;strcpy(eb,s);} if(tw<mw){mw=tw;strcpy(ew,s);} if(tl<ml){ml=tl;strcpy(el,s);}
  }
  printf("rad2 graphs %ld  min[path-4-2e2/n best centre] %.3f  min[worst centre] %.3f  min[2+2e2/n - l] %.3f\n ex %s ex %s ex %s",cnt,mb,mw,ml,eb,ew,el); }
