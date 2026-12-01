"""LHS_tau = E_col(p,j,p',j') [true F; = E1 - a] + sum_rows (g(k)-2) + tau,
tau = min over ALL nonempty subsets beta of the shape's blocks of min_{t in supp alpha_beta} v2 C(2m, t+1),
alpha_beta = coefficients of prod_{b in beta} w_b(c) in the basis C(c,t) (c-polynomial; w_b = prod_{k in b} C(c,k))."""
import sys, itertools
from math import comb
def v2(x):
    x = abs(x); return (x & -x).bit_length() - 1 if x else 10**9
def s2(x): return bin(x).count("1")
def v2C(a, b):
    return s2(b) + s2(a - b) - s2(a) if 0 <= b <= a else 10**9

def mul_basis(P, k):
    """P: dict t -> coeff (basis C(c,t)); multiply by C(c,k)."""
    out = {}
    for l, a in P.items():
        for s in range(max(k, l), k + l + 1):
            out[s] = out.get(s, 0) + a * comb(s, k) * comb(k, s - l)
    return out

def support_block(blocks_subset, cache={}):
    key = tuple(sorted(blocks_subset))
    if key in cache: return cache[key]
    P = {0: 1}
    for b in key:
        for k in b: P = mul_basis(P, k)
    sup = frozenset(t for t, a in P.items() if a)
    cache[key] = sup
    return sup

def run(m, L, R, report=3):
    a = v2(m); mu = 4 * m - 1; N = 2 * m
    def g(k): return k + (k & 1) - v2C(mu, k)       # exact min over rows for even k; lower bound (>=1) for odd k
    F = [0]
    for i in range(2 * R + 6): F.append(F[-1] + v2(m - i))
    def Ecol(p, j, pp, jj):
        q = (j + jj + 1) // 2; r = (p + 1) // 2; rr = (pp + 1) // 2
        return 3 * p // 2 + j + F[j] + 3 * pp // 2 + jj + F[jj] - (q + F[q] + F[r] + F[rr])
    tv = {}
    def vt(t):
        if t not in tv: tv[t] = v2C(N, t + 1)
        return tv[t]
    types = [(k,) for k in range(1, L + 1)] + [(k, l) for k in range(1, L + 1) for l in range(k, L + 1)]
    worst = []; nshapes = 0; ncases = 0
    def rec(start, rows, cur):
        nonlocal nshapes, ncases
        if cur:
            nshapes += 1
            blocks = tuple(cur); t_ = len(blocks)
            tau = 10**9
            for mask in range(1, 1 << t_):
                sub = [blocks[i] for i in range(t_) if (mask >> i) & 1]
                for t in support_block(sub):
                    tau = min(tau, vt(t))
            rowdef = sum(g(k) - 2 for b in blocks for k in b)
            for sides in range(1 << t_):
                p = pp = j = jj = 0
                for bi, b in enumerate(blocks):
                    if (sides >> bi) & 1: pp += len(b); jj += 1
                    else: p += len(b); j += 1
                if j > m or jj > m: continue
                E = Ecol(p, j, pp, jj) + rowdef + tau
                ncases += 1
                worst.append((E, blocks, sides, tau, Ecol(p, j, pp, jj), rowdef))
                if len(worst) > 4000: worst.sort(key=lambda x: x[0]); del worst[report * 5:]
        for ti in range(start, len(types)):
            ty = types[ti]
            if rows + len(ty) > R: continue
            cur.append(ty); rec(ti, rows + len(ty), cur); cur.pop()
    rec(0, 0, [])
    worst.sort(key=lambda x: x[0])
    return a, nshapes, ncases, worst[:report]

if __name__ == "__main__":
    L = int(sys.argv[1]); R = int(sys.argv[2])
    ms = [int(x) for x in sys.argv[3:]]
    for m in ms:
        a, ns, nc, w = run(m, L, R)
        print("m=%d (a=%d) labels<=%d rows<=%d: %d shapes, %d cases; min LHS_tau = %d; worst: %s" % (m, a, L, R, ns, nc, w[0][0], [(x[0], x[1], x[2], 'tau=%d' % x[3], 'Ecol=%d' % x[4], 'rowdef=%d' % x[5]) for x in w]), flush=True)
