// L(r) <= 6 rooted girth-5 graphs (non-root degrees >= 2): max same-layer degree s of N2 vertices,
// and for ecc(r) <= 2 the worst value of sum_{N2}(s-3) - 3|N1| (RG+(6) needs it <= 0 there).
#include <stdio.h>
#include <string.h>
typedef unsigned int U; int n; U adj[32]; int best;
void dfs(int v,U inpath,U forb,int len){ if(len>best) best=len; if(best>6) return; U c=adj[v]&~inpath&~forb; while(c){int w=__builtin_ctz(c); c&=c-1; dfs(w,inpath|(1u<<w),forb|adj[v]|(1u<<v),len+1);} }
int main(){ char s[256]; long cnt=0,s4=0,s4e2=0; int maxs=0,worst=-999; char ws[256]="";
  while(fgets(s,256,stdin)){ n=s[0]-63; memset(adj,0,sizeof adj); int bit=0,x=0; char*p=s+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){x=*p++-63;bit=6;} bit--; if((x>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    int low=0,lv=-1; for(int a=0;a<n;a++){int d=__builtin_popcount(adj[a]); if(d<2){low++; lv=a;}} if(low>1||n<2) continue;
    for(int r=0;r<n;r++){ if(low==1 && r!=lv) continue; best=0; dfs(r,1u<<r,0,1); if(best>6) continue; cnt++;
      U L[12]; L[0]=1u<<r; U seen=L[0]; int k=0; while(L[k]){U nf=0,mm=L[k]; while(mm){int b=__builtin_ctz(mm);mm&=mm-1;nf|=adj[b];} nf&=~seen; seen|=nf; L[++k]=nf;}
      int ecc=k-1, N1=__builtin_popcount(L[1]), sum=0, has4=0; U t=L[2];
      while(t){int b=__builtin_ctz(t);t&=t-1; int sv=__builtin_popcount(adj[b]&L[2]); if(sv>maxs) maxs=sv; if(sv>=4) has4=1; sum+=sv-3;}
      if(has4){ s4++; if(ecc<=2) s4e2++; }
      if(ecc<=2){ int v=sum-3*N1; if(v>worst){worst=v; strcpy(ws,s);} } } }
  printf("rooted L<=6: %ld, max s(N2) %d, roots with s>=4: %ld (ecc<=2: %ld), worst ecc<=2 value %d at %s",cnt,maxs,s4,s4e2,worst,ws); }
