// closure test for candidate invariants F(G,v) (G connected girth>=5): need F(G,v) <= 1 + max_u F(G_u,u), and base F<=1 for n=1.
// candidates: 0: max(ecc+1,(2m+2)/n)   1: (2m+2)/n with n>=2 (n=1 ->1)   2: ecc+1 + (2m+2-2n)/n  3: max(ecc+1, 2 + 2c/n_comp) 
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned int U; int n; U adj[32]; int NC;
U comp(U alive,int s){ U seen=1u<<s,fr=seen; while(fr){U nf=0,m=fr; while(m){int b=__builtin_ctz(m);m&=m-1;nf|=adj[b];} nf&=alive&~seen; seen|=nf; fr=nf;} return seen; }
int ecc(U S,int v){ U seen=1u<<v,fr=seen; int d=0; while(1){U nf=0,m=fr; while(m){int b=__builtin_ctz(m);m&=m-1;nf|=adj[b];} nf&=S&~seen; if(!nf)break; seen|=nf; fr=nf; d++;} return d; }
U core2(U S){ int ch=1; while(ch){ch=0; U t=S; while(t){int a=__builtin_ctz(t);t&=t-1; if(__builtin_popcount(adj[a]&S)<2){S&=~(1u<<a);ch=1;}}} return S; }
int ceilq(int a,int b){ return (a+b-1)/b; }
double F(int c,U S,int v);
double F6(int c,U S,int v){ int k=__builtin_popcount(S); if(k==1) return 1; int e2=0; U t=S; while(t){int a=__builtin_ctz(t);t&=t-1; e2+=__builtin_popcount(adj[a]&S);}
  double best=ecc(S,v)+1; if(c!=7){ double r=ceilq(e2+2,k); if(r>best) best=r; }
  U H=core2(S); if(H>>v&1){ H=comp(H,v); int kh=__builtin_popcount(H); int eh=0; t=H; while(t){int a=__builtin_ctz(t);t&=t-1; eh+=__builtin_popcount(adj[a]&H);}
    int Dh=ceilq(eh,kh); if(__builtin_popcount(adj[v]&H)>=Dh && Dh+1>best) best=Dh+1; if(c!=7){ double r=ceilq(eh+2,kh); if(r>best) best=r; } }
  return best; }
double F(int c,U S,int v){ if(c>=6) return F6(c,S,v); int k=__builtin_popcount(S); int e2=0; U t=S; while(t){int a=__builtin_ctz(t);t&=t-1; e2+=__builtin_popcount(adj[a]&S);} 
  double avg=(k==1)?1.0:(double)(e2+2)/k; int ec=ecc(S,v);
  switch(c){ case 0: return (ec+1>avg)?ec+1:avg; case 1: return avg; case 2: return (k==1)?1.0: ec+1+(double)(e2+2-2*k)/k; case 4: { int cyc=(e2/2>=k); return (k==1)?1.0:avg+(cyc?0.5:0);} case 5: { int cyc=(e2/2>=k); return (k==1)?1.0:avg+(cyc?1.0:0);} case 3: {double a=(k==1)?1.0:2+(double)(e2-2*k+2)/k; return (ec+1>a)?ec+1:a;} }
  return 0; }
int main(int argc,char**argv){ int c=atoi(argv[1]); char s[256]; long cnt=0,bad=0;
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    U all=(n==32)?~0u:((1u<<n)-1);
    for(int v=0;v<n;v++){ double f=F(c,all,v), bestu=-1; U t=adj[v]; while(t){int u=__builtin_ctz(t);t&=t-1; U alive=all&~(1u<<v)&~(adj[v]&~(1u<<u)); U C=comp(alive,u); double g=F(c,C,u); if(g>bestu)bestu=g;}
      if(f>1+bestu+1e-9){bad++; if(bad<4) printf("FAIL c%d v%d F%.3f best%.3f %s",c,v,f,1+bestu,s);} }
    cnt++; }
  printf("cand %d graphs %ld bad %ld\n",c,cnt,bad); }
