"""Bucket margin for M = {k^r} on the g-side (h = 0), all r <= R at once.
Col_r = r! * sum over occupancy patterns of prod (single: 2 C(c,k); pair: C(c,k)^2) * C(2m-J, m)
Row: v2 = r (k - v2 C(mu,k)) + v2(r! e_r(y)), y_i = C(2i,k), i < 2m.
E(r) = row + vfact(2m) + vfact(2m-r) + v2(Col_r) - 2 vfact(2m) - s2(m)."""
import sys
from math import comb, factorial
from fractions import Fraction
MOD = 600; MASK = (1 << MOD) - 1
def v2(x):
    x = abs(x); return (x & -x).bit_length() - 1 if x else 10**6
def s2(x): return bin(x).count("1")
def vfact(n): return n - s2(n)

def run(m, k, R):
    mu = 4 * m - 1
    # column DP: state (t placed, J used) -> value mod 2^MOD
    dp = [[0] * (R + 1) for _ in range(R + 1)]
    dp[0][0] = 1
    for c in range(2 * m):
        a = comb(c, k) & MASK
        if a == 0:
            continue
        s1 = (2 * a) & MASK; s2v = (a * a) & MASK
        nd = [row[:] for row in dp]
        for t in range(R + 1):
            for J in range(R):
                val = dp[t][J]
                if not val: continue
                if t + 1 <= R:
                    nd[t + 1][J + 1] = (nd[t + 1][J + 1] + val * s1) & MASK
                if t + 2 <= R:
                    nd[t + 2][J + 1] = (nd[t + 2][J + 1] + val * s2v) & MASK
        dp = nd
    # rows: p_s and Newton
    y = [comb(2 * i, k) for i in range(2 * m)]
    p = [0] + [sum(x ** s for x in y) for s in range(1, R + 1)]
    e = [Fraction(1)]
    for q in range(1, R + 1):
        e.append(sum(((-1) ** (i - 1)) * e[q - i] * p[i] for i in range(1, q + 1)) / q)
    wk = k - (s2(k) + s2(mu - k) - s2(mu))
    base = 2 * vfact(2 * m) + s2(m)
    out = []
    for r in range(1, R + 1):
        col = 0
        for J in range(R + 1):
            if dp[r][J]:
                col = (col + dp[r][J] * (comb(2 * m - J, m) & MASK)) & MASK
        vcol = v2(col) + v2(factorial(r))
        er = e[r]   # sum over SUBSETS of r rows (functions h), not labelled slots
        vrow = r * wk + v2(er.numerator) - v2(er.denominator)
        E = vrow + vfact(2 * m) + vfact(2 * m - r) + vcol - base
        out.append((r, E, vrow, vcol))
    vp = [v2(p[s]) for s in range(1, min(R, 12) + 1)]
    return wk, vp, out

if __name__ == "__main__":
    m = int(sys.argv[1]); k = int(sys.argv[2]); R = int(sys.argv[3])
    wk, vp, out = run(m, k, R)
    print("m=%d v2(m-1)=%d k=%d w_k=%d  v2(p_s) s=1..: %s" % (m, v2(m - 1), k, wk, vp))
    print("  r: E (vrow, vcol)")
    print("  " + "  ".join("%d:%d(%d,%d)" % t for t in out))
    print("  min E = %d at r=%d" % min((t[1], t[0]) for t in out))
