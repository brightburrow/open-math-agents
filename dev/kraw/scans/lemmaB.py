"""Lemma B slack per shape for even m.  Shape = multiset of blocks (1 or 2 labelled rows sharing a column).
S_shape = sum over INJECTIVE assignments of blocks to columns c<2m of prod_b w_b(c), w_b(c) = prod_{k in b} C(c,k).
gain = v2(S_shape);  slackB = gain - a.   Etot = E_col(p,j,p',j') [true F, incl -a] + sum_rows (g(k)-2) + gain  (needs >= 1)."""
import sys, itertools
from math import comb
exec(open('bucketdp.py').read().split("def col_sum")[0])   # v2, s2, vfact helpers
def min_gain(m, k):
    mu = 4 * m - 1
    def v2C(a, b): return s2(b) + s2(a - b) - s2(a)
    return min(k + v2C(mu - k, 2 * i - k) - v2C(mu, 2 * i) for i in range((k + 1) // 2, 2 * m))

def S_shape(m, blocks, Cc):
    t = len(blocks); full = (1 << t) - 1
    dp = [0] * (1 << t); dp[0] = 1
    for c in range(2 * m):
        w = []
        for b in blocks:
            x = 1
            for k in b: x *= Cc[c][k]
            w.append(x)
        for mask in range(full - 1, -1, -1):          # descending so each column is used once
            v = dp[mask]
            if not v: continue
            for bi in range(t):
                if not (mask >> bi) & 1 and w[bi]:
                    dp[mask | (1 << bi)] += v * w[bi]
    return dp[full]

def run(m, L, maxrows):
    a = v2(m)
    Cc = [[comb(c, k) for k in range(L + 1)] for c in range(2 * m)]
    g = {k: min_gain(m, k) for k in range(1, min(L + 1, 4 * m - 1))}
    F = [0]
    for i in range(2 * maxrows + 6): F.append(F[-1] + v2(m - i))
    def Ecol(p, j, pp, jj):
        q = (j + jj + 1) // 2; r = (p + 1) // 2; rr = (pp + 1) // 2
        return 3 * p // 2 + j + F[j] + 3 * pp // 2 + jj + F[jj] - (q + F[q] + F[r] + F[rr])
    types = [(k,) for k in range(1, L + 1)] + [(k, l) for k in range(1, L + 1) for l in range(k, L + 1)]
    best = (10**9, None); bestB = (10**9, None); nshape = 0; nsides = 0; bad = []
    def rec(start, rows, cur):
        nonlocal best, bestB, nshape, nsides
        if cur:
            nshape += 1
            blocks = list(cur)
            S = S_shape(m, blocks, Cc); gain = v2(S) if S else 10**6
            sl = gain - a
            if sl < bestB[0]: bestB = (sl, tuple(blocks), gain)
            t = len(blocks)
            for sides in range(1 << t):
                p = pp = j = jj = 0; gs = 0
                for bi, b in enumerate(blocks):
                    rowsb = len(b)
                    if (sides >> bi) & 1: pp += rowsb; jj += 1
                    else: p += rowsb; j += 1
                    gs += sum(g[k] - 2 for k in b)
                if j > m or jj > m: continue
                E = Ecol(p, j, pp, jj) + gs + gain
                nsides += 1
                if E < best[0]: best = (E, tuple(blocks), sides, gain, Ecol(p, j, pp, jj), gs)
                if E < 1 and len(bad) < 5: bad.append((E, tuple(blocks), sides, gain))
        for ti in range(start, len(types)):
            ty = types[ti]
            if rows + len(ty) > maxrows: continue
            cur.append(ty); rec(ti, rows + len(ty), cur); cur.pop()
    rec(0, 0, [])
    return a, nshape, nsides, best, bestB, bad

if __name__ == "__main__":
    m = int(sys.argv[1]); L = int(sys.argv[2]); R = int(sys.argv[3])
    a, ns, nd, best, bestB, bad = run(m, L, R)
    print("m=%d (a=%d, odd=%d) labels<=%d rows<=%d: %d shapes, %d (shape,side) cases" % (m, a, m >> a, L, R, ns, nd))
    print("   min slackB = v2(S) - a = %d at blocks %s (v2 S = %d)" % (bestB[0], bestB[1], bestB[2]))
    print("   min Etot = %d at blocks %s sides %s (gain %d, Ecol %d, rowdef %d); cases with Etot<1: %s" % (best[0], best[1], best[2], best[3], best[4], best[5], bad))
