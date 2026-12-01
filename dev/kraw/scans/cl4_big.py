"""CL4 (core_low_smallD_pure) at huge s0 with a secondary spike: is it true without the cap?
K = local dominant height (<= 8 s0 + 2 under P3; <= 6 s0 + 4 under Cap), s0 = ss + 2^(V2-1)*odd.
LHS = q + 1 + K + Pc(s0) + Pc(o-1-s0) + Pc(w'-1-s0); RHS = 3p/2 + j + 3p'/2 + j' + Pc(j''-1-s0) + side."""
def v2(x): return (x & -x).bit_length() - 1
def psic(K, x):
    s = x; k = 1
    while k <= K - 1 and (x >> k):
        s += x >> k; k += 1
    return s

def check(s0, K, cap_low):
    # P3 below s0 (only small s matter; far s have tiny valuations)
    for s in range(0, 200):
        if s < s0 and min(1 + v2(s0 - s), K) > cap_low(2 * s + 1):
            return None
    best = None
    for d0 in range(0, 4):
        o = s0 + 1 + d0
        for eta in (0, 1):
            u = 2 * o + eta
            for jj in range(0, 14):
                def dval(s):
                    return K if s == s0 else min(1 + v2(abs(s0 - s)), K)
                side = min(3 * pp // 2 + sum(dval(s) for s in range(((pp + 1) // 2) // 2, jj // 2)) for pp in range(jj, 2 * jj + 1)) + jj
                for qo in range(0, 6):
                    for ro in range(0, 6):
                        q, r = u + qo, u + ro
                        if min(q, r) != u: continue
                        w = max(q, r)
                        for j in (2 * q - jj - 1, 2 * q - jj):
                            if j < jj or (j + jj + 1) // 2 != q: continue
                            for p in (2 * r - 1, 2 * r):
                                if not (j <= p <= 2 * j) or (p + 1) // 2 != r: continue
                                D = j // 2 - w // 2
                                if not (D < o - 1): continue
                                L = q + 1 + K + psic(K, s0) + psic(K, o - 1 - s0) + psic(K, w // 2 - 1 - s0)
                                R = 3 * p // 2 + j + psic(K, j // 2 - 1 - s0) + side
                                if best is None or R - L < best[0]:
                                    best = (R - L, d0, eta, qo, ro, j - 4 * o, jj)
    return best

P3 = lambda i: 4 * i - 2
CAP = lambda i: min(4 * i - 2, 3 * i + 1)
for ss in (1, 2, 3):
    for label, capf, Kmax in (("P3", P3, lambda s0: 8 * s0 + 2), ("Cap", CAP, lambda s0: 6 * s0 + 4)):
        V2 = capf(2 * ss + 1)
        s0 = ss + 2 ** (V2 - 1)
        res = check(s0, Kmax(s0), capf)
        print("%s s*=%d V2=%d s0=%d K=%s: min(RHS-LHS) = %s" % (label, ss, V2, s0, "8s0+2" if label == "P3" else "6s0+4", res), flush=True)
