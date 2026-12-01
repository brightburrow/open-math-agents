import sys
def v2(x): return (x & -x).bit_length()-1 if x else 10**9
def s2(x): return bin(x).count("1")
def weight_ok(m):
    mu=4*m-1; bl=mu.bit_length()
    return all(s2(k)+s2(mu-k)-s2(mu)+2 <= k+k%2 for k in range(1, bl+4))
def e1min(m, J):
    F=[0]
    for i in range(J+3): F.append(F[-1] + (0 if i==0 else v2(m-i)))
    W=[0]*(J+1)
    for j in range(1,J+1):
        W[j]=min(3*p//2-F[(p+1)//2] for p in range(j,2*j+1))+j+F[j]
    best=None
    for j in range(J+1):
        for jj in range(j,J+1):
            if j==0 and jj==0: continue
            q=(j+jj+1)//2; E=W[j]+W[jj]-q-F[q]
            if best is None or E<best[0]: best=(E,j,jj)
    return best
J=int(sys.argv[1])
res=[]
for istar in range(2, 41, 2):
    cap=4*istar-2+v2(istar)
    for e in sorted({cap, cap-1, cap-2, 3*istar+1, 3*istar, 3*istar-1, cap+1, 12, 20}):
        if e < 1: continue
        for odd in (1,3):
            m = istar + (2**e)*odd
            if m & (m-1)==0: continue
            if v2(m) != v2(istar): continue
            w = weight_ok(m)
            b = e1min(m, min(J, m - 1))
            res.append((b[0], istar, e, cap, odd, w, b[1], b[2]))
res.sort()
print("adversarial m = i* + 2^e*odd (even i*), J=%d: lowest E1 (E1, i*, e, cap, odd, weight_ok, j, j'):" % J)
for r in res[:10]: print("  ", r)
print("min E1 among weight-OK m:", min((r for r in res if r[5]), default=None))
print("min E1 among weight-OK m with e <= 3i*+1:", min((r for r in res if r[5] and r[2] <= 3*r[1]+1), default=None))
