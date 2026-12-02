/* Scan of the class n = 4 (mod 32), n > 4  (n = 4m, m = 1 mod 8, v = v2(m-1) = v2(n-4) - 2 >= 3).
   For every such n (stride over indices for parallel slices) print one TSV line with exact integer data:
     n  v2(n-4)  n%64 n%128 n%256   gmin kmin   deficient labels (k:2-g(k) ..., g(k)=k+[k odd]-v2 C(n-1,k) < 2)
     cap_excess (max over t = 4 mod 8, 28<=t<n of v2(n-t)-(3t/4+3), and t)
     crude (per-term route): min over windows j,j'<=J of  Ecol + (p+p')(gmin-2)
     exact label-k^r buckets (r<=R) for each deficient label k (k<=KB): "k:minE@r" (E from bucket_r40.py, 2-adic exact)
   Weight condition  <=>  no deficient label (v2 C(n-1,l)+2 <= l+l%2 for all l).
   Usage: scan4 NMAX NBUCKET R slice nslices          (bucket data only for n <= NBUCKET) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
typedef long long ll;
static int s2(ll x){return __builtin_popcountll((unsigned long long)x);}
static int v2l(ll x){ if(x<=0) return 999; return __builtin_ctzll((unsigned long long)x);}
static int v2C(ll a, ll b){ if(b<0||b>a) return 999; return s2(b)+s2(a-b)-s2(a);}
static int vfact(ll n){ return (int)(n - s2(n)); }
static int v2u(u128 x){ if(x==0) return 128; unsigned long long lo=(unsigned long long)x; if(lo) return __builtin_ctzll(lo); return 64+__builtin_ctzll((unsigned long long)(x>>64)); }
static u128 inv_odd(u128 a){ u128 x=a; for(int i=0;i<8;i++) x*=2-a*x; return x; } /* a*x=1 mod 2^128 */
/* C(N,K) mod 2^128 and valuation: returns value, sets *val (v2, >=128 -> value 0) */
static u128 binom128(ll N, ll K, int *val){
  if(K<0||K>N){*val=999;return 0;}
  if(K>N-K) K=N-K;
  u128 num=1, den=1; int e=0;
  for(ll i=1;i<=K;i++){
    ll a=N-K+i, b=i; int ea=__builtin_ctzll((unsigned long long)a), eb=__builtin_ctzll((unsigned long long)b);
    num*= (u128)(a>>ea); den*=(u128)(b>>eb); e+=ea-eb;
  }
  u128 r=num*inv_odd(den);
  *val=e; if(e>=128){return 0;} return r<<e;
}
#define RMAX 48
/* exact label-k^r bucket: returns min_r E(r), argmin; flag invalid (precision) */
static int bucket(ll m, int k, int R, int *bestr, int *valid){
  ll mu=4*m-1; ll twom=2*m;
  if(R>twom) R=(int)twom;
  static u128 B[200]; static u128 dp[RMAX+2][RMAX+2], nd[RMAX+2][RMAX+2];
  static u128 ps[RMAX+2];
  memset(B,0,sizeof B); B[0]=1;
  memset(dp,0,sizeof dp); dp[0][0]=1; memset(ps,0,sizeof ps);
  for(ll c=0;c<4*m;c++){
    /* B holds C(c, j) */
    u128 a=B[k];
    if((c&1)==0){ u128 y=a, pw=1; for(int s=1;s<=R;s++){ pw*=y; ps[s]+=pw; } }
    if(c<twom && a!=0){
      u128 s1=2*a, s2v=a*a;
      memcpy(nd,dp,sizeof dp);
      for(int t=0;t<=R;t++) for(int J=0;J<R;J++){
        u128 val=dp[t][J]; if(!val) continue;
        if(t+1<=R) nd[t+1][J+1]+=val*s1;
        if(t+2<=R) nd[t+2][J+1]+=val*s2v;
      }
      memcpy(dp,nd,sizeof dp);
    }
    for(int j=k;j>=1;j--) B[j]+=B[j-1];
  }
  /* Newton: q e_q = sum_{i=1}^q (-1)^{i-1} e_{q-i} p_i ; track precision */
  static u128 e[RMAX+2]; static int pr[RMAX+2];
  e[0]=1; pr[0]=128;
  for(int q=1;q<=R;q++){
    u128 acc=0; int p=128;
    for(int i=1;i<=q;i++){ u128 term=e[q-i]*ps[i]; if(i%2) acc+=term; else acc-=term; if(pr[q-i]<p) p=pr[q-i]; }
    int a=__builtin_ctz(q); u128 o=(u128)(q>>a);
    acc*=inv_odd(o); acc>>=a; p-=a; /* precision after dividing by 2^a */
    e[q]=acc; pr[q]=p;
  }
  int wk = k - v2C(mu,k);
  int base=2*vfact(twom)+s2(m);
  int bestE=1<<30; *bestr=0; *valid=1;
  for(int r=1;r<=R;r++){
    int ve=v2u(e[r]); if(ve>=pr[r]) {*valid=0; continue;}
    u128 col=0;
    for(int J=0;J<=R;J++){ if(!dp[r][J]) continue; int vb; u128 cb=binom128(twom-J,m,&vb); col+=dp[r][J]*cb; }
    int vc=v2u(col); if(vc>=128){ continue; /* column sum vanishes mod 2^128: E large */ }
    int vrf=0; for(int x=2;x<=r;x++) vrf+=__builtin_ctz(x);
    int E=r*wk+ve+vfact(twom)+vfact(twom-r)+vc+vrf-base;
    if(E<bestE){bestE=E;*bestr=r;}
  }
  return bestE;
}
int main(int argc,char**argv){
  ll NMAX=atoll(argv[1]), NB=atoll(argv[2]); int R=atoi(argv[3]); int sl=atoi(argv[4]), ns=atoi(argv[5]);
  ll idx=0;
  for(ll n=36;n<=NMAX;n+=32,idx++){
    if(idx%ns!=sl) continue;
    ll m=n/4, mu=n-1; int bl=0; while((1LL<<bl)<=mu) bl++;
    int v=v2l(n-4);
    /* labels */
    int gmin=1<<20,kmin=0; char defl[512]; defl[0]=0; int nd=0; int defk[64];
    for(int k=1;k<=bl+4&&k<=mu;k++){
      int g=k+(k&1)-v2C(mu,k);
      if(g<gmin){gmin=g;kmin=k;}
      if(g<2){ char tmp[32]; sprintf(tmp,"%d:%d ",k,2-g); strcat(defl,tmp); if(nd<64) defk[nd++]=k; }
    }
    /* cap */
    int capx=-(1<<20), capt=0;
    for(ll t=28;t<n&&t<=4*bl+60;t+=8){ int x=v2l(n-t)-(int)(3*t/4+3); if(x>capx){capx=x;capt=(int)t;} }
    /* crude per-term route window J=60 */
    int J=60; if(J>m) J=(int)m;
    static ll F[200], W[200];
    F[0]=0; for(int i=0;i<J+2;i++) F[i+1]=F[i]+v2l(m-i);
    ll d=gmin-2;
    for(int j=0;j<=J;j++){ ll g=1LL<<40; for(int p=j;p<=2*j;p++){ ll t=3LL*p/2-F[(p+1)/2]+(ll)p*d; if(t<g) g=t; } W[j]=g+j+F[j]; }
    ll best=1LL<<40;
    for(int j=0;j<=J;j++) for(int jj=0;jj<=J;jj++){ if(!j&&!jj) continue; int q=(j+jj+1)/2; ll E=W[j]+W[jj]-q-F[q]; if(E<best) best=E; }
    printf("%lld\t%d\t%lld\t%lld\t%lld\t%d\t%d\t%s\t%d@%d\t%lld",n,v,n%64,n%128,n%256,gmin,kmin,nd?defl:"-",capx,capt,best);
    if(n<=NB){
      printf("\t");
      if(!nd) printf("-");
      for(int a=0;a<nd;a++){ int br,valid; int E=bucket(m,defk[a],R,&br,&valid); printf("%d:%d@%d%s ",defk[a],E,br,valid?"":"?"); }
    }
    printf("\n"); fflush(stdout);
  }
  return 0;
}
