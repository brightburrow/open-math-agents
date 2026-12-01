"""Exact bucket margins via DP (n = 4m, m odd, mu = 4m-1).
Column side for label multisets Hc, Gc (dict label -> count):
  Col = sum_{psi,phi disjoint, <=2 rows/col} 2^{|I|+|J|} wt wt' C(2m-|I|-|J|, m-|I|)   (mod 2^MOD)
Row side:  per-term  = sum of min gains;  bucket = v2( sum over injective row assignments of
  prod_r Rn(2i_r,k_r)/C(mu,2i_r) )  (exact Fractions, DP over rows).
E = row + v((2m-p)!) + v((2m-p')!) + v(Col) - 2 v((2m)!) - s2(m)."""
import sys
from fractions import Fraction
from math import comb, factorial
MOD = 160
MASK = (1 << MOD) - 1

def v2(x):
    x = abs(x)
    return (x & -x).bit_length() - 1 if x else MOD
def s2(x): return bin(x).count("1")
def vfact(n): return n - s2(n)
def v2frac(f): return v2(f.numerator) - v2(f.denominator)

def col_sum(m, Hc, Gc):
    labels = sorted(set(Hc) | set(Gc))
    hk = tuple(Hc.get(k, 0) for k in labels); gk = tuple(Gc.get(k, 0) for k in labels)
    L = len(labels)
    # state: (hrem tuple, grem tuple, I, J) -> value
    dp = {(hk, gk, 0, 0): 1}
    for c in range(2 * m):
        Cc = [comb(c, k) & MASK for k in labels]
        nd = dict()
        def add(key, val):
            nd[key] = (nd.get(key, 0) + val) & MASK
        for (hr, gr, I, J), val in dp.items():
            add((hr, gr, I, J), val)
            for side in (0, 1):
                rem = hr if side == 0 else gr
                # one row
                for a in range(L):
                    if rem[a] >= 1:
                        r2 = list(rem); r2[a] -= 1; r2 = tuple(r2)
                        w = val * rem[a] * 2 * Cc[a]
                        add((r2, gr, I + 1, J) if side == 0 else (hr, r2, I, J + 1), w)
                # two rows
                for a in range(L):
                    for b in range(a, L):
                        if a == b and rem[a] >= 2:
                            mult = rem[a] * (rem[a] - 1) // 2
                        elif a != b and rem[a] >= 1 and rem[b] >= 1:
                            mult = rem[a] * rem[b]
                        else:
                            continue
                        r2 = list(rem); r2[a] -= 1; r2[b] -= 1; r2 = tuple(r2)
                        w = val * mult * 2 * Cc[a] * Cc[b]
                        add((r2, gr, I + 1, J) if side == 0 else (hr, r2, I, J + 1), w)
        dp = nd
    zero = tuple(0 for _ in labels)
    tot = 0
    for (hr, gr, I, J), val in dp.items():
        if hr == zero and gr == zero:
            tot = (tot + val * (comb(2 * m - I - J, m - I) & MASK)) & MASK
    return tot

def row_ratio(m, i, k):
    mu = 4 * m - 1
    if k > 2 * i: return Fraction(0)
    return Fraction((-2) ** k * comb(mu - k, 2 * i - k), comb(mu, 2 * i))

def row_bucket_v(m, Cnt):
    """v2 of sum over injective assignments of the label multiset Cnt to rows 0..2m-1 of prod ratios."""
    labels = sorted(Cnt); start = tuple(Cnt[k] for k in labels)
    dp = {start: Fraction(1)}
    for i in range(2 * m):
        nd = dict(dp)
        for rem, val in dp.items():
            for a, k in enumerate(labels):
                if rem[a] >= 1:
                    r2 = list(rem); r2[a] -= 1; r2 = tuple(r2)
                    nd[r2] = nd.get(r2, Fraction(0)) + val * rem[a] * row_ratio(m, i, k) / 1
        dp = nd
    # each assignment of distinct rows to the (distinguishable) labelled rows counted with multiplicity
    zero = tuple(0 for _ in labels)
    tot = dp.get(zero, Fraction(0))
    # the DP counts injective maps of LABELLED slots to rows: every function h is counted prod c_k! times
    corr = sum(v2(factorial(c)) for c in Cnt.values())
    return (v2frac(tot) - corr) if tot != 0 else 10**6

def min_gain(m, k):
    mu = 4 * m - 1
    def v2C(a, b): return s2(b) + s2(a - b) - s2(a)
    return min(k + v2C(mu - k, 2 * i - k) - v2C(mu, 2 * i) for i in range((k + 1) // 2, 2 * m))

def evaluate(m, Hc, Gc, rows_exact=False):
    p = sum(Hc.values()); pp = sum(Gc.values())
    col = col_sum(m, Hc, Gc)
    vcol = v2(col)
    base = 2 * vfact(2 * m) + s2(m)
    per_term = sum(min_gain(m, k) * c for k, c in Hc.items()) + sum(min_gain(m, k) * c for k, c in Gc.items())
    Eterm = per_term + vfact(2 * m - p) + vfact(2 * m - pp) + vcol - base
    Ebucket = None
    if rows_exact:
        rv = (row_bucket_v(m, Hc) if Hc else 0) + (row_bucket_v(m, Gc) if Gc else 0)
        Ebucket = rv + vfact(2 * m - p) + vfact(2 * m - pp) + vcol - base
    return Eterm, Ebucket, vcol
