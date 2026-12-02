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

def lg(K): return (K+1).bit_length()-1  # floor(log2(K+1))
EGmin={}   # key -> (val,m,cfg)
def upd(d,k,v,info):
    if k not in d or v<d[k][0]: d[k]=(v,)+info
Qmin={}; QK={}; QKc={}
EGn_m={}   # (n,m)-> min EG ; for joint
Qn_m={}
offs={}    # offset stats E_G - E_odd
offmin=[10**9,None]; offmax=[-10**9,None]; offcnt={}
def configs(n):
    for p in range(0,n+1):
        pp=n-p
        if p==0: continue
        for j in range(1,p+1):
            if not(p<=2*j): continue
            for jp in (range(0,1) if pp==0 else range(1,pp+1)):
                if pp>0 and not(pp<=2*jp): continue
                yield p,j,pp,jp
def scan(m,tag):
    a=v2(m); N=m-1; M=m-1
    def mkF(mm):
        Fp=[0]
        for i in range(0,12): Fp.append(min(INF,Fp[-1]+v2(mm-i)))
        return Fp
    Fm=mkF(m); FM=mkF(M)
    def S(F,p,j):
        if p==0: return 0
        r=(p+1)//2
        return 3*p//2+j+F[j]-F[r]
    for n in range(1,9):
        for (p,j,pp,jp) in configs(n):
            q=(j+jp+1)//2
            if max(j,jp,(p+1)//2,(pp+1)//2,q)>m: continue
            E=S(Fm,p,j)+S(Fm,pp,jp)-q-Fm[q]
            EG=E+a
            kind='paired' if (p>j or pp>jp) else 'singleton'
            cfg=(p,j,pp,jp)
            upd(EGmin,(n,'all'),EG,(m,cfg)); upd(EGmin,(n,kind),EG,(m,cfg))
            key=(n,m)
            if key not in EGn_m or EG<EGn_m[key]: EGn_m[key]=EG
            # M=m-1 identity
            if p>=j+1 and pp>=jp+1 and jp>=1:
                P,J,Pp,Jp=p-2,j-1,pp-2,jp-1
                if P>=0 and Pp>=0:
                    qq=(J+Jp+1)//2
                    if max(J,Jp,(P+1)//2,(Pp+1)//2,qq)<=M:
                        Eo=S(FM,P,J)+S(FM,Pp,Jp)-qq-FM[qq]
                        if Eo<INF//2:
                            d=EG-Eo
                            offcnt[d]=offcnt.get(d,0)+1
                            if d<offmin[0]: offmin[0]=d; offmin[1]=(m,cfg,EG,Eo)
                            if d>offmax[0]: offmax[0]=d; offmax[1]=(m,cfg,EG,Eo)
    # labels
    kmax=4*m.bit_length()+8
    tight=[k for k in range(1,kmax+1) if gK(m,k)==2]
    labs=sorted(set(l for l in BASE+tight if gK(m,l) is not None))
    nl=len(labs); L=np.array(labs,dtype=np.int64)
    G=np.array([gK(m,l)-2 for l in labs],dtype=np.int64)
    Kmax=4*max(labs)
    vs=np.full(Kmax+3,INF,dtype=np.int64)
    for s in range(1,min(Kmax+2,2*m)+1): vs[s]=vbin(2*m,s)
    T={lo:np.minimum.accumulate(vs[lo+1:Kmax+2]) for lo in set(labs)}
    for n in range(1,5):
        idx=combos(nl,n)
        Ls=L[idx]; lo=Ls.min(axis=1); K=Ls.sum(axis=1); g=G[idx].sum(axis=1)
        tau=np.empty(len(idx),dtype=np.int64)
        for l in set(lo.tolist()):
            msk=lo==l
            tau[msk]=T[l][K[msk]-l]
        valid=tau<INF//2
        Q=np.where(valid,tau-a+g,10**9)
        i=int(np.argmin(Q)); 
        Qn_m[(n,m)]=int(Q[i])
        upd(Qmin,n,int(Q[i]),(m,[int(x) for x in Ls[i]],int(tau[i]),a,int(g[i])))
        lk=np.zeros(len(K),dtype=np.int64)
        for t in range(0,40):
            lk[(K+1)>=(1<<t)]=t
        adj=np.where(valid,Q+lk-1,10**9)   # Q + (floor(log2(K+1))-1)
        i=int(np.argmin(adj))
        upd(QK,n,int(adj[i]),(m,[int(x) for x in Ls[i]],int(Q[i]),int(lk[i])))
        for t in set(lk[valid].tolist()):
            mk=valid&(lk==t)
            i=int(np.argmin(np.where(mk,Q,10**9)))
            upd(QKc,(n,t),int(Q[i]),(m,[int(x) for x in Ls[i]]))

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

used=0
for m,tag in sorted(ms.items()):
    if not(weight_ok(m) and cap_ok(m)): continue
    used+=1; scan(m,tag)
o=[f"m used {used}"]
o.append("1. min E_G by n and kind (val, m, (p,j,p',j')):")
for n in range(1,9):
    o.append(f" n={n}: "+" | ".join(f"{k}: {EGmin[(n,k)]}" for k in ('all','paired','singleton') if (n,k) in EGmin))
o.append("   min E_G (n>=2) vs n: "+str([(n,EGmin[(n,'all')][0]) for n in range(2,9)]))
o.append("   E_G - (floor(n/2)+2) min by n: "+str([(n,EGmin[(n,'all')][0]-(n//2+2)) for n in range(1,9)]))
o.append("   E_G - (n+1)? min by n: "+str([(n,EGmin[(n,'all')][0]-(n+1)) for n in range(1,9)]))
o.append("2. min Q by n (val, m, labels, tau, a, sum(g-2)):")
for n in range(1,5): o.append(f" n={n}: {Qmin[n]}")
o.append(" min Q by (n, floor(log2(K+1))):")
for n in range(1,5):
    o.append(f" n={n}: "+", ".join(f"t={t}:{QKc[(n,t)][0]}" for t in sorted(t for (nn,t) in QKc if nn==n)))
o.append(" min of Q+floor(log2(K+1))-1 by n (>=0 means Q>=-d(K) with d=floor(log2(K+1))-1):")
for n in range(1,5): o.append(f" n={n}: {QK[n]}")
o.append("3. joint: min over m of (min E_G(n,m)+min Q(n,m)), n=1..4:")
for n in range(1,5):
    best=min((EGn_m[(n,m)]+Qn_m[(n,m)],m) for (nn,m) in EGn_m if nn==n and (n,m) in Qn_m)
    o.append(f" n={n}: min Etot-by-split {best}")
o.append(" global Q min for n>=2: %s"%min(Qmin[n][0] for n in range(2,5)))
o.append("4. E_G - E_odd(p-2,j-1,p'-2,j'-1): min %s at %s; max %s at %s; value counts %s"%(offmin[0],offmin[1],offmax[0],offmax[1],dict(sorted(offcnt.items()))))
open('dev/kraw/scans/margin_even_split_out.txt','w').write('\n'.join(o)+'\n')
print('\n'.join(o))
