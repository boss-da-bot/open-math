/* Referee check (REVIEW.md): stress the GENERAL (not minimal-counterexample) lemmas inside the
   E2-RG+(7) and E2-RG+(8) proofs on annealed dense E2 rooted graphs (ecc(r)=2, girth>=5, L(r)<=l).
   T7 (e2_rgplus7_proof.md Step 2, F1+F2): l=7, w in N2 with s(w)>=5, i, v in S(u_i)-w, b in S(v)-u_i, and some
       unblocked j  =>  S(b)-v inside S(w) u C(q_i), and each a in S(b) cap C(q_i) - S(w) is adjacent to u_j for
       every unblocked j  (so s(b)<=3).
   T8 (e2_rgplus8_proof.md Lemma C): l=8, s(w)>=6, chain (i,v,b,c), U>=1 => every a in S(c)-b is in S(w), S(u_i),
       or in (C(pi v) u C(q_i)) and adjacent to u_j for all unblocked j; s(c)<=4; U>=2 => third kind empty.
   usage: e2lemmas l a csize iters seed */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
#define MAXN 64
int n,l,A,CS; u64 adj[MAXN]; int par[MAXN]; /* vertex 0 = r, 1..A = N1, rest N2 */
static int found;
static void dfs(int last,u64 blocked,int len){
  if(found) return;
  if(len>l){found=1;return;}
  u64 c=adj[last]&~blocked;
  while(c){int v=__builtin_ctzll(c); c&=c-1; dfs(v,blocked|adj[last]|(1ULL<<v),len+1); if(found)return;}
}
int lgen=0; int Lle(void){ int sv=l; if(lgen) l=lgen; found=0; dfs(0,1ULL,1); l=sv; return !found; }
int girthok(int x,int y){ /* adding edge x-y keeps girth>=5: no common nbr, no path of length 2 between nbrs */
  if(adj[x]>>y&1) return 0;
  if(adj[x]&adj[y]) return 0;
  u64 nx=adj[x]; while(nx){int u=__builtin_ctzll(nx); nx&=nx-1; if(adj[u]&adj[y]) return 0;}
  return 1;
}
#define S(v) (adj[v]&N2mask)
u64 N2mask;
long long t7prem=0,t7fail=0,t8prem=0,t8fail=0,t8u2=0;
int pc(u64 x){return __builtin_popcountll(x);}
u64 C(int p){ return adj[p]&N2mask; }

long long tcprem=0,tcfail=0;
static int chainx[16]; static int Tt; static int cw, ci, cus[64], ck;
static void lemmaC_check(void){
  int t=Tt; int xt=chainx[t], xt1=chainx[t-1];
  /* blocked */
  u64 unb=0; int U=0;
  for(int j=0;j<ck;j++) if(j!=ci){ int uj=cus[j],qj=par[uj]; int bl=0;
    for(int m=1;m<=t;m++){ if(par[chainx[m]]==qj) bl=1; if(m>=2 && (adj[chainx[m]]>>uj&1)) bl=1; }
    if(!bl){unb|=1ULL<<j; U++;} }
  if(U<1) return;
  tcprem++;
  /* allowed sets: S(x_-1)=S(w), S(x_0)=S(u_i), S(x_1..x_{t-3}) */
  u64 rest=S(xt)&~(1ULL<<xt1); int bad=0; int extra=0; int cntin[16]; memset(cntin,0,sizeof cntin);
  u64 x=rest; while(x){int a=__builtin_ctzll(x); x&=x-1; int hit=-2;
    if(adj[cw]>>a&1) hit=-1; else if(adj[cus[ci]]>>a&1) hit=0; else for(int m=1;m<=t-3;m++) if(adj[chainx[m]]>>a&1){hit=m;break;}
    if(hit>-2){ cntin[hit+1]++; if(cntin[hit+1]>1) bad=1; continue; }
    extra++;
    if(U>=2) bad=1;
    else { for(int j=0;j<ck;j++) if(unb>>j&1) if(!(adj[a]>>cus[j]&1)) bad=1; }
  }
  if(extra>1) bad=1;
  if(bad) tcfail++;
}
static void chain_dfs(int m){
  if(m>Tt){ lemmaC_check(); return; }
  int last=chainx[m-1];
  u64 c=S(last);
  while(c){int v=__builtin_ctzll(c); c&=c-1;
    if(v==cw) continue;
    /* v must be non-adjacent to w and to chainx[0..m-2] and not on chain */
    if(adj[cw]>>v&1) continue; int ok=1;
    for(int q=0;q<=m-2;q++) if(chainx[q]==v || (adj[chainx[q]]>>v&1)) ok=0;
    if(!ok) continue;
    chainx[m]=v; chain_dfs(m+1);
  }
}
void testC(void){
  Tt=l-5;
  for(int w=A+1;w<n;w++){ int s=pc(S(w)); if(s<l-2) continue;
    cw=w; ck=0; u64 t=S(w); while(t){cus[ck++]=__builtin_ctzll(t); t&=t-1;}
    for(int i=0;i<ck;i++){ ci=i; chainx[0]=cus[i]; chain_dfs(1); }
  }
}

long long states=0, skipped=0;
void test(void){
  if(!Lle()){ skipped++; return; } states++;
  testC();
  for(int w=A+1;w<n;w++){
    int s=pc(S(w));
    int P=par[w];
    if(l==7 && s>=5){
      u64 Sw=S(w); int us[64],k=0; u64 t=Sw; while(t){us[k++]=__builtin_ctzll(t); t&=t-1;}
      for(int i=0;i<k;i++){ int ui=us[i]; int qi=par[ui];
        u64 vs=S(ui)&~(1ULL<<w);
        while(vs){int v=__builtin_ctzll(vs); vs&=vs-1;
          u64 bs=S(v)&~(1ULL<<ui);
          while(bs){int b=__builtin_ctzll(bs); bs&=bs-1;
            u64 unb=0; for(int j=0;j<k;j++) if(j!=i){ int uj=us[j],qj=par[uj];
              if(par[v]==qj||par[b]==qj||(adj[b]>>uj&1)) continue; unb|=1ULL<<j; }
            if(!unb) continue;
            t7prem++;
            u64 rest=S(b)&~(1ULL<<v); int bad=0;
            u64 x=rest; while(x){int a=__builtin_ctzll(x); x&=x-1;
              if(Sw>>a&1) continue;
              if(par[a]!=qi){bad=1;break;}
              for(int j=0;j<k;j++) if(unb>>j&1) if(!(adj[a]>>us[j]&1)) bad=1;
            }
            if(pc(S(b))>3) bad=1;
            if(bad){ t7fail++; }
          }
        }
      }
    }
    if(l==8 && s>=6){
      u64 Sw=S(w); int us[64],k=0; u64 t=Sw; while(t){us[k++]=__builtin_ctzll(t); t&=t-1;}
      for(int i=0;i<k;i++){ int ui=us[i]; int qi=par[ui];
        u64 vs=S(ui)&~(1ULL<<w);
        while(vs){int v=__builtin_ctzll(vs); vs&=vs-1;
          u64 bs=S(v)&~(1ULL<<ui);
          while(bs){int b=__builtin_ctzll(bs); bs&=bs-1;
            u64 cs=S(b)&~(1ULL<<v)&~adj[w];
            while(cs){int c=__builtin_ctzll(cs); cs&=cs-1;
              u64 unb=0; int U=0;
              for(int j=0;j<k;j++) if(j!=i){ int uj=us[j],qj=par[uj];
                if(par[v]==qj||par[b]==qj||par[c]==qj||(adj[b]>>uj&1)||(adj[c]>>uj&1)) continue; unb|=1ULL<<j; U++; }
              if(U<1) continue;
              t8prem++; if(U>=2) t8u2++;
              int bad=0, third=0;
              u64 x=S(c)&~(1ULL<<b); while(x){int a=__builtin_ctzll(x); x&=x-1;
                if(Sw>>a&1) continue; if(adj[ui]>>a&1) continue;
                if(par[a]!=par[v] && par[a]!=qi){bad=1;break;}
                for(int j=0;j<k;j++) if(unb>>j&1) if(!(adj[a]>>us[j]&1)) bad=1;
                third++;
              }
              if(pc(S(c))>4) bad=1;
              if(U>=2 && third) bad=1;
              if(bad) t8fail++;
            }
          }
        }
      }
    }
  }
}
double rnd(void){return rand()/(RAND_MAX+1.0);}
int main(int argc,char**argv){
  l=atoi(argv[1]); A=atoi(argv[2]); CS=atoi(argv[3]); long iters=atol(argv[4]); srand(atoi(argv[5])); if(argc>6) lgen=atoi(argv[6]); /* control: generate with L<=lgen but test lemmas for l */
  n=1+A+A*CS; if(n>MAXN){fprintf(stderr,"too big\n");return 1;}
  memset(adj,0,sizeof adj); N2mask=0;
  for(int p=1;p<=A;p++){ adj[0]|=1ULL<<p; adj[p]|=1ULL; par[p]=0;
    for(int c=0;c<CS;c++){ int v=1+A+(p-1)*CS+c; par[v]=p; adj[p]|=1ULL<<v; adj[v]|=1ULL<<p; N2mask|=1ULL<<v; } }
  int e=0; long tested=0; int beste=0;
  for(long it=0;it<iters;it++){
    int x=(rnd()<0.7)? A+1+(rand()%3)*CS : A+1+rand()%(n-A-1); int y=A+1+rand()%(n-A-1);
    if(x==y||par[x]==par[y]) continue;
    if(adj[x]>>y&1){ /* remove with small prob */
      if(rnd()<0.05){ adj[x]&=~(1ULL<<y); adj[y]&=~(1ULL<<x); if(Lle()) e--; else { adj[x]|=1ULL<<y; adj[y]|=1ULL<<x; } }
      continue;
    }
    if(!girthok(x,y)) continue;
    adj[x]|=1ULL<<y; adj[y]|=1ULL<<x;
    if(!Lle()){ adj[x]&=~(1ULL<<y); adj[y]&=~(1ULL<<x); continue; }
    e++; if(e>beste) beste=e;
    if(it%50==0){ test(); tested++; }
  }
  test();
  int maxs=0; for(int v=A+1;v<n;v++) if(pc(S(v))>maxs) maxs=pc(S(v));
  printf("states %lld (skipped L>l: %lld) LemmaC_l premises %lld fails %lld | ",states,skipped,tcprem,tcfail); printf("l=%d a=%d cs=%d final H-edges %d (best %d) max s %d | T7 premises %lld fails %lld | T8 premises %lld (U>=2: %lld) fails %lld\n",
    l,A,CS,e,beste,maxs,t7prem,t7fail,t8prem,t8u2,t8fail);
}
