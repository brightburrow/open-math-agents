"""Exact core inequality margin  T = E + sum(gK-2) + tau  (Lean margin_even_core_lo) for labels in {1,2} (gK=2 both),
n = n1+n2 rows (n1 labels 1, n2 labels 2), all (p,j,p',j'), real m.  T>=1 required.  Adversarial m = i0 + c 2^e."""
import sys
from math import comb
def v2(x): return (x&-x).bit_length()-1
def vC(n,k): return bin(k).count('1')+bin(n-k).count('1')-bin(n).count('1')
def weight_ok(m):
    N=4*m-1
    return all(vC(N,k)+2<=k+k%2 for k in range(1,min(N,400)))
def cap_ok(m):
    return all(v2(m-i)<=3*i+1 for i in range(4,min(m,80),2))
def run(m,NMAX):
    F=[0]
    for i in range(NMAX+3): F.append(F[-1]+v2(m-i))
    a=v2(m)
    def S(p,j): return 0 if p==0 else 3*p//2+j+F[j]-F[(p+1)//2]
    # E_min(n) over splits
    Emin={}
    for n in range(1,NMAX+1):
        best=None
        for p in range(n,(n+1)//2-1,-1):
            pp=n-p
            for j in range((p+1)//2,p+1):
                if pp==0:
                    q=(j+1)//2; E=S(p,j)-q-F[q]; c=(p,j,0,0)
                    if best is None or E<best[0]: best=(E,c)
                else:
                    for jp in range((pp+1)//2,pp+1):
                        q=(j+jp+1)//2; E=S(p,j)+S(pp,jp)-q-F[q]
                        if best is None or E<best[0]: best=(E,(p,j,pp,jp))
        Emin[n]=best
    res=[]
    for n in range(2,NMAX+1):
        for n2 in range(0,n+1):
            n1=n-n2; lo=1 if n1>0 else 2; K=n1+2*n2
            tau=min(vC(2*m,t+1) for t in range(lo,K+1))
            T=Emin[n][0]+tau
            res.append((T,n,n1,n2,Emin[n][1],tau))
    return min(res)
if __name__=="__main__":
    NMAX=int(sys.argv[1]); out=[]
    cands=set()
    for i0 in (0,2,4,6,8,10,12,14,16,18,20,24,32):
        for e in range(1,70):
            for c in (1,3,5):
                m=i0+c*2**e
                if m>=2 and m%2==0 and m>2*NMAX+4: cands.add(m)
    for m in range(4,300,2): cands.add(m)
    worst=[]
    for m in sorted(cands):
        if not(weight_ok(m) and cap_ok(m)): continue
        r=run(m,NMAX)
        if r[0]<1: worst.append((m,r))
    print("NMAX",NMAX,"failing m (T<1):",len(worst))
    for m,r in worst[:40]: print(" m=%d (a=%d) T=%d n=%d n1=%d n2=%d cfg(p,j,p',j')=%s tau=%d"%(m,v2(m),r[0],r[1],r[2],r[3],r[4],r[5]))
