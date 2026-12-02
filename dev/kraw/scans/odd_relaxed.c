/* Odd model, relaxed cap: aseq(i*)=e, a_i=min(v2|i-i*|,e) odd i, 0 even. i*=2A+1.  Hyp: a_i<=4i-2 (i>=1), a_i<=3i+4 (odd i>=7), A>=A0.
   E(P,J,P',J') = RHS-LHS-1 where  LHS=Q+F(Q)+1+F(R)+F(R'), RHS = floor(3P/2)+J+F J + (same'), Q=(J+J'+1)/2, R=(P+1)/2.
   Reports min over configs of E - floor(n/D) for several D, n=P+P' (n<=NMAX).  */
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static int v2(ll x){int v=0; if(x==0) return 99; if(x<0)x=-x; while(!(x&1)){x>>=1;v++;} return v;}
#define MAXN 90
int NMAX, A0;
ll mn[6][MAXN+1]; ll mA[6][MAXN+1], me[6][MAXN+1]; int mc[6][MAXN+1][4];
int Ds[6]={1,2,3,4,8,16};
static void test(ll A, ll e){
  ll a[MAXN*2+16], F[MAXN*2+17]; int W=NMAX+4;
  for(int i=0;i<=W;i++){
    if(i%2==0) a[i]=0; else if(i==2*A+1) a[i]=e; else { ll d=v2((ll)i-(2*A+1)); a[i]=d<e?d:e; }
    if(i>=1 && a[i]>4LL*i-2) return;
    if(i>=7 && a[i]>3LL*i+4) return;
  }
  if(2*A+1>W){ if(e>8*A+2) return; if(2*A+1>=7 && e>3*(2*A+1)+4) return; }
  F[0]=0; for(int i=0;i<=W;i++) F[i+1]=F[i]+a[i];
  static ll S[MAXN+2][MAXN+2];
  for(int p=1;p<=NMAX;p++) for(int j=(p+1)/2;j<=p;j++) S[p][j]=3*p/2+j+F[j]-F[(p+1)/2];
  for(int n=1;n<=NMAX;n++) for(int p=n;p>=(n+1)/2;p--){ int pp=n-p;
    for(int j=(p+1)/2;j<=p;j++){
      if(pp==0){ int q=(j+1)/2; ll E=S[p][j]-q-F[q]-1; for(int d=0;d<6;d++){ ll v=E-n/Ds[d]; if(v<mn[d][n]){mn[d][n]=v;mA[d][n]=A;me[d][n]=e;mc[d][n][0]=p;mc[d][n][1]=j;mc[d][n][2]=0;mc[d][n][3]=0;}} }
      else for(int jp=(pp+1)/2;jp<=pp;jp++){ int q=(j+jp+1)/2; ll E=S[p][j]+S[pp][jp]-q-F[q]-1;
        for(int d=0;d<6;d++){ ll v=E-n/Ds[d]; if(v<mn[d][n]){mn[d][n]=v;mA[d][n]=A;me[d][n]=e;mc[d][n][0]=p;mc[d][n][1]=j;mc[d][n][2]=pp;mc[d][n][3]=jp;}} }
    }}
}
int main(int argc,char**argv){
  NMAX=atoi(argv[1]); A0=atoi(argv[2]); int sl=atoi(argv[3]), ns=atoi(argv[4]);
  for(int d=0;d<6;d++) for(int n=0;n<=MAXN;n++) mn[d][n]=1LL<<40;
  ll idx=0;
  for(ll A=A0;A<=2500;A++){ if((idx++)%ns!=sl) continue; ll emax=A<=80?8*A+6:50; for(ll e=1;e<=emax;e++) test(A,e);}
  for(int s=0;s<=40;s++) for(int b=1;b<=40;b++) for(int c=1;c<=5;c+=2){ ll A=s+((ll)c<<b); if(A<=2500||A<A0) continue; if((idx++)%ns!=sl) continue; for(ll e=1;e<=60;e++) test(A,e);}
  for(int d=0;d<6;d++) for(int n=1;n<=NMAX;n++) printf("R %d %d %lld %lld %lld %d %d %d %d\n",Ds[d],n,mn[d][n],mA[d][n],me[d][n],mc[d][n][0],mc[d][n][1],mc[d][n][2],mc[d][n][3]);
}
