"""LHS_tau at spike-visible windows: shapes = a copies of single block (kA) + b copies of single block (kB) (kA may be 0 = absent),
all splits across h/g sides.  m = i* + 3*2^e (cap-max e = 3i*+1).  tau from exact supports of C(c,kA)^x C(c,kB)^y."""
import sys
from math import comb
def v2(x):
    x = abs(x); return (x & -x).bit_length() - 1 if x else 10**9
def s2(x): return bin(x).count("1")
def v2C(a, b): return s2(b) + s2(a - b) - s2(a) if 0 <= b <= a else 10**9
def mul_basis(P, k):
    out = {}
    for l, a in P.items():
        for s in range(max(k, l), k + l + 1):
            out[s] = out.get(s, 0) + a * comb(s, k) * comb(k, s - l)
    return out
def run(istar, e, kA, kB, nmax):
    m = istar + 3 * (1 << e); N = 2 * m; mu = 4 * m - 1
    def g(k): return k + (k & 1) - v2C(mu, k)
    F = [0]
    for i in range(4 * nmax + 8): F.append(F[-1] + v2(m - i))
    def Ecol(p, j, pp, jj):
        q = (j + jj + 1) // 2; r = (p + 1) // 2; rr = (pp + 1) // 2
        return 3 * p // 2 + j + F[j] + 3 * pp // 2 + jj + F[jj] - (q + F[q] + F[r] + F[rr])
    vt = {}
    def V(t):
        if t not in vt: vt[t] = v2C(N, t + 1)
        return vt[t]
    # tau table: tmin[x][y] = min over (a<=x, b<=y, a+b>=1) of min_{t in supp(C^a C^b)} V(t)
    polyA = [{0: 1}]
    for x in range(nmax): polyA.append(mul_basis(polyA[-1], kA) if kA else polyA[-1])
    tau = {}
    for y in range(nmax + 1):
        P = None
        for x in range(nmax + 1 if kA else 1):
            if y == 0: poly = polyA[x]
            else:
                poly = tauP[(x, y - 1)]
                poly = mul_basis(poly, kB)
            tauP[(x, y)] = poly
            if x + y == 0: tau[(x, y)] = 10**9; continue
            tt = min(V(t) for t, a in poly.items() if a and t >= 1)
            prev = [tau.get((x - 1, y), 10**9), tau.get((x, y - 1), 10**9)]
            tau[(x, y)] = min(tt, *prev)
    return m, g, Ecol, tau
tauP = {}
def search(istar, e, kA, kB, nmax):
    global tauP; tauP = {}
    m, g, Ecol, tau = run(istar, e, kA, kB, nmax)
    best = None; ncase = 0
    ra = (g(kA) - 2) if kA else 0; rb = g(kB) - 2
    for x1 in (range(nmax + 1) if kA else [0]):
        for x2 in (range(nmax + 1 - x1) if kA else [0]):
            for y1 in range(nmax + 1):
                for y2 in range(nmax + 1 - y1):
                    x = x1 + x2; y = y1 + y2
                    if x + y == 0 or x + y > nmax: continue
                    p = kA * 0 + x1 + y1; pp = x2 + y2; j = x1 + y1; jj = x2 + y2
                    ta = tau[(x, y)]
                    E = Ecol(p, j, pp, jj) + ra * x + rb * y + ta
                    q = (j + jj + 1) // 2
                    vis = max(j, jj, q, (p + 1) // 2, (pp + 1) // 2) > istar
                    ncase += 1
                    if vis and (best is None or E < best[0]): best = (E, x1, x2, y1, y2, ta, Ecol(p, j, pp, jj))
    return m, ncase, best
if __name__ == "__main__":
    istar = int(sys.argv[1]); e = int(sys.argv[2]); nmax = 2 * istar + 6
    KA = [int(x) for x in sys.argv[3].split(",")] if len(sys.argv) > 3 else (0, 1, 2, 3)
    KB = [int(x) for x in sys.argv[4].split(",")] if len(sys.argv) > 4 else (2, 3, 4, 5, 6, 8, 12)
    rows = []
    for kA in KA:
        for kB in KB:
            if kA == kB or (kA and kA > kB): continue
            m, nc, best = search(istar, e, kA, kB, nmax)
            rows.append((best[0] if best else None, kA, kB, best))
            print("i*=%d e=%d kA=%d kB=%d nmax=%d: %d cases; min LHS_tau over spike-visible = %s" % (istar, e, kA, kB, nmax, nc, best), flush=True)
