import sys, itertools, time
exec(open('bucketdp.py').read())
from math import comb, factorial
from collections import Counter

def rowv_int(m, Cnt):
    """v2 of sum over functions h with label multiset Cnt (integers, y_k(i) = C(2i,k)) divided out of A_0 and weights:
       returns sum_k c_k (k - v2 C(mu,k)) + v2 R'(M),  R' = sum_h prod_rows C(2i,k)."""
    mu = 4 * m - 1
    labels = sorted(Cnt); start = tuple(Cnt[k] for k in labels)
    dp = {start: 1}
    for i in range(2 * m):
        ys = [comb(2 * i, k) for k in labels]
        nd = dict(dp)
        for rem, val in dp.items():
            for a_, k in enumerate(labels):
                if rem[a_] >= 1 and ys[a_]:
                    r2 = list(rem); r2[a_] -= 1; r2 = tuple(r2)
                    nd[r2] = nd.get(r2, 0) + val * rem[a_] * ys[a_]
        dp = nd
    tot = dp.get(tuple(0 for _ in labels), 0)
    for c in Cnt.values(): tot //= factorial(c)
    w = sum(c * (k - (s2(k) + s2(mu - k) - s2(mu))) for k, c in Cnt.items())
    return w + (v2(tot) if tot else 10**6)

def Ebucket(m, H, G):
    p = sum(H.values()); pp = sum(G.values())
    rv = (rowv_int(m, H) if H else 0) + (rowv_int(m, G) if G else 0)
    col = col_sum(m, H, G)
    base = 2 * vfact(2 * m) + s2(m)
    return rv + vfact(2 * m - p) + vfact(2 * m - pp) + v2(col) - base

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "check":
        for (m, H, G) in [(17, {4:1}, {4:3}), (33, {}, {4:3}), (12, {}, {1:1}), (24, {1:1}, {2:2})]:
            print(m, H, G, Ebucket(m, H, G), evaluate(m, H, G, rows_exact=True)[1])
    elif mode == "single":
        Mmax = int(sys.argv[2]); K = int(sys.argv[3]); step = int(sys.argv[4])
        worst = {}
        for m in range(6, Mmax + 1, step):
            if m & (m - 1) == 0 or m % 2: continue
            a = v2(m); mu = 4 * m - 1
            for k in range(1, K + 1):
                # single row on g side: E = (k - v2C(mu,k)) + v2(sum_i C(2i,k)) + v2(2 C(2m,k+1) C(2m-1,m-1)) + vfact(2m)+vfact(2m-1) - 2vfact(2m) - s2(m)
                S1 = sum(comb(2 * i, k) for i in range(2 * m))
                E = (k - (s2(k) + s2(mu - k) - s2(mu))) + v2(S1) + 1 + v2(comb(2 * m, k + 1)) + v2(comb(2 * m - 1, m - 1)) + vfact(2 * m - 1) - vfact(2 * m) - s2(m)
                if (a not in worst) or E < worst[a][0]: worst[a] = (E, m, k)
        print("single row, even m <= %d (step %d), labels <= %d: min E per a = v2(m): %s" % (Mmax, step, K, {a: worst[a] for a in sorted(worst)}), flush=True)
    elif mode == "mixed":
        m = int(sys.argv[2]); R = int(sys.argv[3]); labs = [int(x) for x in sys.argv[4].split(",")]
        best = None; n = 0
        for tot in range(4, R + 1):
            for a_ in range(0, tot + 1):
                b = tot - a_
                for Mh in itertools.combinations_with_replacement(labs, a_):
                    for Mg in itertools.combinations_with_replacement(labs, b):
                        if (a_, Mh) > (b, Mg): continue
                        E = Ebucket(m, dict(Counter(Mh)), dict(Counter(Mg))); n += 1
                        if best is None or E < best[0]: best = (E, Mh, Mg)
        print("m=%d (a=%d) mixed multisets with %d..%d rows over labels %s: %d buckets, min E = %s" % (m, v2(m), 4, R, labs, n, best), flush=True)
