import sys, itertools
def v2(x):
    x = abs(x); return (x & -x).bit_length() - 1 if x else 10**9
def s2(x): return bin(x).count("1")
def v2C(a, b): return s2(b) + s2(a - b) - s2(a) if 0 <= b <= a else 10**9
def weight_ok(m):
    mu = 4 * m - 1
    return all(v2C(mu, k) + 2 <= k + k % 2 for k in range(1, mu.bit_length() + 4))

class M:
    def __init__(self, m, L=12, W=60):
        self.m = m; self.a = v2(m); self.L = L
        mu = 4 * m - 1
        self.g = {k: k + (k & 1) - v2C(mu, k) for k in range(1, L + 1)}
        self.tau1 = {t: v2C(2 * m, t + 1) for t in range(1, 8 * L + 2)}
        Wm = min(W, m)
        self.F = [0]
        for i in range(Wm + 3): self.F.append(self.F[-1] + v2(m - i))
        # tauK[K] = min_{1<=t<=K} tau1(t)
        self.tauK = {}
        cur = 10**9
        for t in range(1, 8 * L + 2):
            cur = min(cur, self.tau1[t]); self.tauK[t] = cur
    def Ecol(self, p, j, pp, jj):
        F = self.F
        q = (j + jj + 1) // 2; r = (p + 1) // 2; rr = (pp + 1) // 2
        return 3 * p // 2 + j + F[j] + 3 * pp // 2 + jj + F[jj] - (q + F[q] + F[r] + F[rr])
    def minE1(self, p, pp, oneside=False):
        best = None
        for j in range((p + 1) // 2, p + 1):
            for jj in range((pp + 1) // 2, pp + 1):
                if j + jj < 1 or j > self.m or jj > self.m: continue
                if oneside and pp != 0: continue
                e1 = self.Ecol(p, j, pp, jj) + self.a
                if best is None or e1 < best[0]: best = (e1, j, jj)
        return best

def scan(m, R, L):
    X = M(m, L)
    a = X.a
    res = {"E1_both": None, "E1_one": None, "C2": None, "C3": None, "C3b": None, "C4": None, "Q": None, "Etot": None, "C2p": None}
    bynQ = {}; bynE = {}
    def upd(key, val, info):
        if res[key] is None or val < res[key][0]: res[key] = (val, info)
    # C2
    for k in range(1, L + 1):
        c2 = X.g[k] - 2 + X.tau1[k] - a
        upd("C2", c2, ("k", k))
    for k in range(1, L + 1):
        upd("C2p", X.g[k] - 2 + X.tauK[k] - a, ("k", k))
    # E1 minima by (p, p')
    e1tab = {}
    for n in range(1, R + 1):
        for p in range(0, n + 1):
            b = X.minE1(p, n - p)
            if b: 
                e1tab[(p, n - p)] = b
                upd("E1_both", b[0], ("p,p',j,j'", p, n - p, b[1], b[2]))
                if n - p == 0: upd("E1_one", b[0], ("p,j", p, b[1]))
    for n in range(1, R + 1):
        for labs in itertools.combinations_with_replacement(range(1, L + 1), n):
            K = sum(labs)
            if K + 1 > 8 * L: continue
            tK = X.tauK[K]
            rowdef = sum(X.g[k] - 2 for k in labs)
            Q = rowdef + tK - a
            upd("Q", Q, ("labs", labs))
            if n not in bynQ or Q < bynQ[n][0]: bynQ[n] = (Q, labs)
            tmin = min(X.tau1[k] for k in labs)
            upd("C3", -(tmin - tK), ("labs", labs, "gap=%d" % (tmin - tK)))   # most negative = largest gap
            kmax = max(labs)
            upd("C3b", -(X.tauK[kmax] - tK), ("labs", labs, "gap=%d" % (X.tauK[kmax] - tK)))
            # C4
            vals = [(X.g[k] - 2 + X.tau1[k] - a, k) for k in labs]
            mn = min(vals)
            D4 = tK - X.tau1[mn[1]]
            upd("C4", D4, ("labs", labs, "r*", mn[1]))
            for p in range(0, n + 1):
                if (p, n - p) in e1tab:
                    upd("Etot", e1tab[(p, n - p)][0] + Q, ("labs", labs, "p", p))
                    if n not in bynE or e1tab[(p, n - p)][0] < bynE[n][0]: bynE[n] = (e1tab[(p, n - p)][0], p)
    res['bynQ'] = bynQ; res['bynE'] = bynE
    return res

if __name__ == "__main__":
    R = int(sys.argv[1]); L = int(sys.argv[2])
    for m in [int(x) for x in sys.argv[3:]]:
        assert weight_ok(m), m
        r = scan(m, R, L)
        print("m=%d (a=%d) rows<=%d labels<=%d" % (m, v2(m), R, L))
        for k in ("E1_both", "E1_one", "C2", "C2p", "Q", "Etot", "C3", "C3b", "C4"):
            print("   %-8s min = %s" % (k, r[k]), flush=True)
        print("   per #rows n: min Q / min E1 / sum: %s" % [(n, r["bynQ"][n][0], r["bynE"][n][0], r["bynQ"][n][0] + r["bynE"][n][0]) for n in sorted(r["bynQ"])])
