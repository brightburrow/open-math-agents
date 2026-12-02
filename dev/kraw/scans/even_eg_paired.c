/* min E_G over shapes: kind 0 = both sides paired (p>j, p'>j'), kind 1 = one side p'=0 or others. a>=3 only, cap from i>=4. */
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static int v2(ll x){int v=0; if(x==0) return 99; if(x<0)x=-x; while(!(x&1)){x>>=1;v++;} return v;}
#define MAXN 70
int NMAX; ll best[3][MAXN+1]; ll bA[3][MAXN+1], bE[3][MAXN+1]; int bc[3][MAXN+1][4];
static void test(ll A, ll e){
  ll v[MAXN+8], F[MAXN+9]; int W=NMAX+6;
  for(int i=0;i<=W;i++){
    if(i%2) v[i]=0; else if(i==2*A) v[i]=e; else { ll d=v2((ll)i-2*A); v[i]= d<e?d:e; }
    if(i>=2 && i%2==0){ if(v[i] > 4LL*i-2+v2(i)) return; }
    if(i>=4 && i%2==0){ if(v[i] > 3LL*i+1) return; }
  }
  if(2*A>W){ if(A>=1 && e>8*A-2+v2(2*A)) return; if(2*A>=4 && e>6*A+1) return; }
  F[0]=0; for(int i=0;i<=W;i++) F[i+1]=F[i]+v[i];
  ll a=v[0]; if(a<3) return;
  static ll S[MAXN+2][MAXN+2];
  for(int p=1;p<=NMAX;p++) for(int j=(p+1)/2;j<=p;j++) S[p][j]=3*p/2+j+F[j]-F[(p+1)/2];
  for(int n=2;n<=NMAX;n++) for(int p=n;p>=0;p--){ int pp=n-p;
    for(int j=(p+1)/2;j<=p;j++){ if(p==0 && j!=0) continue;
      int jlo=(pp+1)/2; 
      for(int jp=jlo;jp<=pp;jp++){
        if(p==0&&jp==0) continue; if(p==0&&pp==0) continue;
        if(p==0) continue; /* symmetric: p>=1 */
        int q=(j+jp+1)/2; ll E=S[p][j]+(pp?S[pp][jp]:0)-q-F[q]+a;
        int kind = (p>j && pp>jp)?0:((p>j||pp>jp)?1:2);
        if(E<best[kind][n]){best[kind][n]=E;bA[kind][n]=A;bE[kind][n]=e;bc[kind][n][0]=p;bc[kind][n][1]=j;bc[kind][n][2]=pp;bc[kind][n][3]=jp;}
      }}
  }
}
int main(int argc,char**argv){
  NMAX=atoi(argv[1]);
  for(int c=0;c<3;c++) for(int n=0;n<=MAXN;n++) best[c][n]=1LL<<40;
  for(ll A=0;A<=300;A++){ ll emax=A<=80?6*A+16:60; if(A==0) emax=80; for(ll e=1;e<=emax;e++) test(A,e);}
  for(int c=0;c<3;c++){ printf("kind %d (0 both paired,1 one paired,2 both singleton):\n",c);
    for(int n=2;n<=NMAX;n++) if(best[c][n]<(1LL<<39)) printf("  n=%d E_G=%lld A=%lld e=%lld cfg=%d,%d,%d,%d\n",n,best[c][n],bA[c][n],bE[c][n],bc[c][n][0],bc[c][n][1],bc[c][n][2],bc[c][n][3]); }
}
