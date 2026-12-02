/* Test the reduction E_G(p,j,p',j') >= E_odd(P,J,P',J') + gain, P=max(p-2,j-1), J=j-1 (side nonempty), (0,0) if empty.
   Even model (A,e): v(i) even i: e (i=2A), min(v2|i-2A|,e); odd i: 0.  a=v(0).  F(k)=sum_{i<k} v(i).
   odd F_M(x) = F(x+1)-a.   E_odd = T(P,J)+T(P',J')-Q-F_M(Q)-1, Q=(J+J'+1)/2, T(P,J)=floor(3P/2)+J+F_M(J)-F_M(ceil(P/2)).
   Hypotheses: even weight (i>=2: v<=4i-2+v2 i), cap (i>=4: v<=3i+1), class a<=2 or a>=3 (arg). */
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static int v2(ll x){int v=0; if(x==0) return 99; if(x<0)x=-x; while(!(x&1)){x>>=1;v++;} return v;}
#define MAXN 60
int NMAX, CLS, AMIN;
ll minOdd[6], minEG[6]; /* by kind: 0 PP,1 SP,2 SS,3 P0,4 S0 */
ll minSum[6]; ll cfgS[6][8];
static void test(ll A, ll e){
  ll v[MAXN*2+16], F[MAXN*2+17]; int W=NMAX+6;
  for(int i=0;i<=W;i++){
    if(i%2) v[i]=0; else if(i==2*A) v[i]=e; else { ll d=v2((ll)i-2*A); v[i]= d<e?d:e; }
    if(i>=2 && i%2==0){ if(v[i] > 4LL*i-2+v2(i)) return; }
    if(i>=4 && i%2==0){ if(v[i] > 3LL*i+1) return; }
  }
  if(2*A>W){ if(A>=1 && e>8*A-2+v2(2*A)) return; if(2*A>=4 && e>6*A+1) return; }
  F[0]=0; for(int i=0;i<=W;i++) F[i+1]=F[i]+v[i];
  ll a=v[0]; if(CLS==0 && a>2) return; if(CLS==1 && a<3) return;
  #define FM(x) (F[(x)+1]-a)
  for(int p=1;p<=NMAX;p++) for(int j=(p+1)/2;j<=p;j++) for(int pp=0;pp<=NMAX-p;pp++){
    if(p<pp) continue; /* symmetry: p>=p' */
    for(int jp=(pp+1)/2;jp<=pp;jp++){
      if(pp==0 && jp!=0) continue;
      if(p+pp<2) continue;
      int q=(j+jp+1)/2;
      ll EG = 3*p/2+j+F[j]-F[(p+1)/2] + (pp?3*pp/2+jp+F[jp]-F[(pp+1)/2]:0) - q - F[q] + a;
      int P=p-2>j-1?p-2:j-1, J=j-1, PP=0, JJ=0;
      if(pp){ PP=pp-2>jp-1?pp-2:jp-1; JJ=jp-1; }
      if(P+PP==0) continue;
      int Q=(J+JJ+1)/2;
      ll T1=3*P/2+J+FM(J)-FM((P+1)/2);
      ll T2=PP?3*PP/2+JJ+FM(JJ)-FM((PP+1)/2):0;
      ll Eo=T1+T2-Q-FM(Q)-1;
      int kind = pp==0 ? (p>j?3:4) : ((p>j&&pp>jp)?0:((p>j||pp>jp)?1:2));
      if(Eo<minOdd[kind]){minOdd[kind]=Eo; cfgS[kind][0]=A;cfgS[kind][1]=e;cfgS[kind][2]=p;cfgS[kind][3]=j;cfgS[kind][4]=pp;cfgS[kind][5]=jp;cfgS[kind][6]=EG;}
      ll bound=Eo+EG-Eo; /* = EG */
      if(EG<minEG[kind]) minEG[kind]=EG;
      ll gain=EG-Eo;
      if(Eo<-50) {}
      /* record min of (EG - Eo) */
      static ll mg[6]={1LL<<40,1LL<<40,1LL<<40,1LL<<40,1LL<<40,1LL<<40};
      if(gain<mg[kind]){mg[kind]=gain; minSum[kind]=gain;}
    }}
}
int main(int argc,char**argv){
  NMAX=atoi(argv[1]); CLS=atoi(argv[2]); AMIN=atoi(argv[3]);
  for(int k=0;k<6;k++){minOdd[k]=1LL<<40;minEG[k]=1LL<<40;minSum[k]=1LL<<40;}
  for(ll A=AMIN;A<=40;A++){ ll emax=6*A+10; if(A==0) emax=40; for(ll e=1;e<=emax;e++) test(A,e);}
  const char*nm[]={"PP","SP","SS","P0","S0"};
  for(int k=0;k<5;k++) printf("%s: min E_odd=%lld at A=%lld e=%lld cfg=(%lld,%lld,%lld,%lld) E_G there=%lld | min gain=%lld min E_G=%lld\n",nm[k],minOdd[k],cfgS[k][0],cfgS[k][1],cfgS[k][2],cfgS[k][3],cfgS[k][4],cfgS[k][5],cfgS[k][6],minSum[k],minEG[k]);
}
