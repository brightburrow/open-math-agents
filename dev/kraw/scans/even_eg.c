/* E_G scan for the EVEN model (dominant even index i*=2A, e=v2(m-2A)), n=p+p' rows up to NMAX.
   v(i)=e (i=2A), min(v2|i-2A|,e) (i even != 2A), 0 (i odd);  F(k)=sum_{i<k} v(i); a=v(0).
   Hypotheses: even weight v(i) <= 4i-2+v2(i) (even i>=2), cap v(i) <= 3i+1 (even i>=4), also at i=2A.
   S(p,j)=floor(3p/2)+j+F(j)-F(ceil(p/2)),  E_G = S(p,j)+S(p',j')-q-F(q)+a, q=ceil((j+j')/2).
   Usage: even_eg NMAX slice nslices  (A-slices run in parallel processes). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
static int v2(ll x){int v=0; if(x==0) return 99; if(x<0)x=-x; while(!(x&1)){x>>=1;v++;} return v;}
static int lg2(int x){int l=0; while((1<<(l+1))<=x) l++; return l;}
#define MAXN 70
int NMAX;
ll best[2][MAXN+1]; ll bA[2][MAXN+1], bE[2][MAXN+1]; int bcfg[2][MAXN+1][4];
ll bestrel3 = 1LL<<40; ll rA,rE; int rn, rcfg[4];
ll cnt=0;
static void test(ll A, ll e){
  ll v[MAXN+8]; ll F[MAXN+9];
  int W=NMAX+6;
  for(int i=0;i<=W;i++){
    if(i%2) v[i]=0; else if(i==2*A) v[i]=e; else { ll d=v2((ll)i-2*A); v[i]= d<e?d:e; }
    if(i>=2 && i%2==0){ if(v[i] > 4LL*i-2+v2(i)) return; }
    if(i>=4 && i%2==0){ if(v[i] > 3LL*i+1) return; }
  }
  if(2*A>W){ if(A>=1 && e>8*A-2+v2(2*A)) return; if(2*A>=4 && e>6*A+1) return; }
  F[0]=0; for(int i=0;i<=W;i++) F[i+1]=F[i]+v[i];
  ll a=v[0]; int cls = a>=3;
  cnt++;
  static ll S[MAXN+2][MAXN+2];
  for(int p=1;p<=NMAX;p++) for(int j=(p+1)/2;j<=p;j++) S[p][j]=3*p/2+j+F[j]-F[(p+1)/2];
  for(int n=2;n<=NMAX;n++){
    ll mn=1LL<<40; int bc[4]={0,0,0,0};
    for(int p=n;p>=(n+1)/2;p--){ int pp=n-p;
      for(int j=(p+1)/2;j<=p;j++){
        if(pp==0){ int q=(j+1)/2; ll E=S[p][j]-q-F[q]+a; if(E<mn){mn=E;bc[0]=p;bc[1]=j;bc[2]=0;bc[3]=0;} }
        else for(int jp=(pp+1)/2;jp<=pp;jp++){ int q=(j+jp+1)/2; ll E=S[p][j]+S[pp][jp]-q-F[q]+a; if(E<mn){mn=E;bc[0]=p;bc[1]=j;bc[2]=pp;bc[3]=jp;} }
      }
    }
    if(mn<best[cls][n]){best[cls][n]=mn;bA[cls][n]=A;bE[cls][n]=e;memcpy(bcfg[cls][n],bc,sizeof bc);}
    if(cls){ ll rel=mn-lg2(2*n+1); if(rel<bestrel3){bestrel3=rel;rA=A;rE=e;rn=n;memcpy(rcfg,bc,sizeof bc);} }
  }
}
int main(int argc,char**argv){
  NMAX=atoi(argv[1]); int sl=atoi(argv[2]), ns=atoi(argv[3]);
  for(int c=0;c<2;c++) for(int n=0;n<=MAXN;n++) best[c][n]=1LL<<40;
  /* A small: all e up to cap; A mid: e<=60; A structured: s+2^b*c */
  ll idx=0;
  for(ll A=0;A<=3000;A++){
    if((idx++)%ns!=sl) continue;
    ll emax = A<=80 ? 6*A+8+8 : 60; if(A==0) emax=80;
    for(ll e=1;e<=emax;e++) test(A,e);
  }
  for(int s=0;s<=40;s++) for(int b=1;b<=40;b++) for(int c=1;c<=5;c+=2){
    ll A=s+((ll)c<<b); if(A<=3000) continue;
    if((idx++)%ns!=sl) continue;
    for(ll e=1;e<=70;e++) test(A,e);
  }
  printf("slice %d: %lld configs\n",sl,cnt);
  for(int c=0;c<2;c++) for(int n=2;n<=NMAX;n++)
    printf("R %d %d %lld %lld %lld %d %d %d %d\n",c,n,best[c][n],bA[c][n],bE[c][n],bcfg[c][n][0],bcfg[c][n][1],bcfg[c][n][2],bcfg[c][n][3]);
  printf("REL %lld %lld %lld %d %d %d %d %d\n",bestrel3,rA,rE,rn,rcfg[0],rcfg[1],rcfg[2],rcfg[3]);
  return 0;
}
