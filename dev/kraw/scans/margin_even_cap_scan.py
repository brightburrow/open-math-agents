import itertools, random, sys, math
import numpy as np
random.seed(12345)
INF=10**6
pc=lambda x: bin(x).count('1')
def v2(x):
    if x==0: return INF
    return (x&-x).bit_length()-1
def vbin(n,k):  # v2 C(n,k), None if zero
    if k<0 or k>n: return None
    return pc(k)+pc(n-k)-pc(n)
def gK(m,k):
    b=vbin(m-1,k//4)
    if b is None: return None
    return k+k%2-b
def weight_ok(m):
    N=m-1
    for k in range(1,4*m.bit_length()+12):
        b=vbin(N,k//4)
        if b is None: continue
        if b+2>k+k%2: return False
    return True
def cap_ok(m):
    # v2(m-i)<=log2(m)<bitlen; cap 3i+1>=bitlen once i>=bitlen/3, so i up to bitlen suffices
    for i in range(8,min(m-1,m.bit_length()+2)+1,2):
        if i<m and v2(m-i)>3*i+1: return False
    return True
BASE=list(range(1,13))+[2**b-1 for b in range(1,8)]+[2**b for b in range(1,8)]
combcache={}
def combos(nl,n):
    key=(nl,n)
    if key not in combcache:
        combcache[key]=np.array(list(itertools.combinations_with_replacement(range(nl),n)),dtype=np.int64)
    return combcache[key]
def scan(m,tag,keep=10):
    a=v2(m); N=m-1
    Fp=[0]
    for i in range(0,8): Fp.append(Fp[-1]+v2(m-i))
    F=lambda k: Fp[k]
    kmax=4*m.bit_length()+8
    tight=[k for k in range(1,kmax+1) if gK(m,k)==2]
    labs=sorted(set(l for l in BASE+tight if gK(m,l) is not None))
    nl=len(labs); L=np.array(labs,dtype=np.int64)
    G=np.array([gK(m,l)-2 for l in labs],dtype=np.int64)
    Kmax=4*max(labs)
    vs=np.full(Kmax+3,INF,dtype=np.int64)
    for s in range(1,min(Kmax+2,2*m)+1): vs[s]=vbin(2*m,s)
    T={}
    for lo in set(labs):
        T[lo]=np.minimum.accumulate(vs[lo+1:Kmax+2])  # index K-lo
    # E options per n
    def S(p,j):
        if p==0: return 0
        r=(p+1)//2
        return 3*p//2+j+F(j)-F(r)
    best={}
    for n in range(1,5):
        opts=[]
        for p in range(1,n+1):
            pp=n-p
            for j in range(1,p+1):
                if not(p<=2*j): continue
                for jp in (range(0,1) if pp==0 else range(1,pp+1)):
                    if pp==0 and jp!=0: continue
                    if pp>0 and not(pp<=2*jp): continue
                    q=(j+jp+1)//2
                    if max(j,jp,(p+1)//2,(pp+1)//2,q)>m: continue
                    E=S(p,j)+S(pp,jp)-q-F(q)
                    opts.append((E,p,j,pp,jp))
        if opts: best[n]=min(opts)
    out=[]
    for n in best:
        idx=combos(nl,n)
        Ls=L[idx]; lo=Ls.min(axis=1); K=Ls.sum(axis=1); g=G[idx].sum(axis=1)
        tau=np.empty(len(idx),dtype=np.int64)
        for l in set(lo.tolist()):
            msk=lo==l
            tau[msk]=T[l][K[msk]-l]
        valid=tau<INF//2
        tot=np.where(valid,best[n][0]+g+tau,10**9)
        ii=np.argsort(tot)[:keep]
        for i in ii:
            if tot[i]<10**9:
                out.append((int(tot[i]),m,a,tag,[int(x) for x in Ls[i]],best[n],int(g[i]),int(tau[i])))
    out.sort(key=lambda x:x[0])
    return out[:keep]

def crt_m(a,i0,e):
    # m = 2^a mod 2^(a+1); m = i0+2^e mod 2^(e+1)
    m1,r1=2**(a+1),2**a
    m2,r2=2**(e+1),(i0+2**e)%2**(e+1)
    if m1>m2: m1,r1,m2,r2=m2,r2,m1,r1
    if (r2-r1)%m1: return None
    return r2,m2
ms={}
for m in range(2,601,2):
    ms.setdefault(m,'even<=600')
skipped=[]
adv=0
for a in range(1,7):
    for i0 in (2,4,6,8,10,12,16):
        cap=3*i0+1 if i0>=8 else 3*i0+1+8
        for e in range(1,cap+1):
            r=crt_m(a,i0,e)
            if r is None: continue
            r0,mod=r
            found=[]; t=0
            while len(found)<3:
                m=r0+t*mod; t+=1
                if m>i0+1 and m>=2: found.append(m)
            found.append(r0+random.getrandbits(40)*mod+(mod*0))
            for m in found:
                if v2(m)!=a or v2(m-i0)!=e: continue
                ms.setdefault(m,f'adv a={a} i0={i0} e={e}'); adv+=1
res=[]; used=0
for m,tag in sorted(ms.items()):
    if not(weight_ok(m) and cap_ok(m)):
        skipped.append((m,tag)); continue
    used+=1
    res+=scan(m,tag)
res.sort(key=lambda x:x[0])
lines=[f"m candidates {len(ms)}, used (weight+cap ok) {used}, skipped {len(skipped)}"]
adv_skipped=[(m,t) for m,t in skipped if t.startswith('adv')]
lines.append(f"adversarial skipped {len(adv_skipped)} e.g. {adv_skipped[:5]}")
lines.append(f"even<=600 skipped {len([1 for m,t in skipped if t.startswith('even')])}: {[m for m,t in skipped if t.startswith('even')][:40]}")
per={}
for r in res: per[r[2]]=min(per.get(r[2],10**9),r[0])
lines.append(f"overall min Etot {res[0][0]}; per a {dict(sorted(per.items()))}; any Etot<1: {res[0][0]<1}")
lines.append("worst 10 (Etot, m, a, tag, labels(first p -> h-side), (E,p,j,p',j'), sum(gK-2), tau):")
for r in res[:10]: lines.append(str(r))
lines.append("count of used m with min Etot==1: %d"%len({r[1] for r in res if r[0]==res[0][0]}))
open('dev/kraw/scans/margin_even_cap_out.txt','w').write('\n'.join(lines)+'\n')
print('\n'.join(lines))
