"""Per-shape Etot at adversarial even m with a cap-max spike, label-1 shapes (u single blocks (1), v pair blocks (1,1)).
S(u,v) = u! v! [x^u y^v] prod_{c<N} (1 + c x + c^2 y),  N = 2m,  exact via log/exp with Faulhaber power sums.
Etot = E_col(p,j,p',j') (true F of this m) + v2(S)   [row gains: g(1) = 2 for odd mu, so no row deficiency]."""
import sys
from fractions import Fraction
from math import comb, factorial
def v2(x):
    x = abs(x); return (x & -x).bit_length() - 1 if x else 10**9
def bernoulli(n):
    B = [Fraction(0)] * (n + 1); B[0] = Fraction(1)
    for mm in range(1, n + 1):
        B[mm] = -sum(comb(mm + 1, k) * B[k] for k in range(mm)) / (mm + 1)
    return B
def power_sums(N, D):
    B = bernoulli(D + 1)
    P = [Fraction(N)]   # d = 0: sum_{c<N} 1 = N  (c^0 = 1 including c = 0)
    for d in range(1, D + 1):
        s = sum(comb(d + 1, j) * B[j] * Fraction(N) ** (d + 1 - j) for j in range(d + 1))   # B_1 = -1/2: sum to N-1
        P.append(s / (d + 1))
    return P
def S_table(N, T):
    P = power_sums(N, 2 * T + 2)
    # L[(a,b)] = coef of x^a y^b in sum_c log(1 + c x + c^2 y)
    L = {}
    for a in range(0, T + 1):
        for b in range(0, T + 1 - a):
            if a + b == 0: continue
            s = a + b
            L[(a, b)] = Fraction((-1) ** (s - 1) * comb(s, a), s) * P[a + 2 * b]
    # exp of bivariate series truncated at total degree T:  G = exp(L);  use G' via x d/dx + y d/dy (total degree operator)
    G = {(0, 0): Fraction(1)}
    for deg in range(1, T + 1):
        for a in range(deg + 1):
            b = deg - a
            acc = Fraction(0)
            for (la, lb), lv in L.items():
                if la <= a and lb <= b and (la, lb) != (0, 0):
                    g = G.get((a - la, b - lb))
                    if g is not None: acc += (la + lb) * lv * g
            G[(a, b)] = acc / deg
    return {(a, b): G[(a, b)] * factorial(a) * factorial(b) for (a, b) in G}

def run(istar, e, T, odd=3):
    m = istar + odd * (1 << e)
    N = 2 * m
    St = S_table(N, T)
    F = [0]
    for i in range(T + 4): F.append(F[-1] + v2(m - i) if i > 0 else F[-1] + v2(m))
    def Fk(k): return F[k]
    def Ecol(p, j, pp, jj):
        q = (j + jj + 1) // 2; r = (p + 1) // 2; rr = (pp + 1) // 2
        return 3 * p // 2 + j + Fk(j) + 3 * pp // 2 + jj + Fk(jj) - (q + Fk(q) + Fk(r) + Fk(rr))
    best = None; bestplain = None
    for (u, v), S in St.items():
        if u + v == 0: continue
        assert S.denominator == 1, (u, v, S)
        vs = v2(int(S)) if S != 0 else 10**6
        for u1 in range(u + 1):
            for v1 in range(v + 1):
                u2, v2_ = u - u1, v - v1
                p = u1 + 2 * v1; j = u1 + v1; pp = u2 + 2 * v2_; jj = u2 + v2_
                if (j, p) > (jj, pp) and False: continue
                Ec = Ecol(p, j, pp, jj)
                Et = Ec + vs
                sees = max(j, jj) > istar or max((p + 1) // 2, (pp + 1) // 2, (j + jj + 1) // 2) > istar
                if best is None or Et < best[0]: best = (Et, u, v, u1, v1, vs, Ec, sees)
                if sees and (bestplain is None or Et < bestplain[0]): bestplain = (Et, u, v, u1, v1, vs, Ec)
    return m, v2(m), best, bestplain

if __name__ == "__main__":
    for istar in (4, 8, 16):
        for e in (3 * istar + 1, 3 * istar - 2, 12):
            if e < 1: continue
            T = istar + 3
            m, a, best, bp = run(istar, e, T)
            print("i*=%d e=%d (m = i* + 3*2^e, a=%d), shapes u+v <= %d: min Etot = %d at (u,v)=(%d,%d) h-side (%d,%d) v2S=%d Ecol=%d sees_spike=%s | min over spike-visible: %s"
                  % (istar, e, a, T, best[0], best[1], best[2], best[3], best[4], best[5], best[6], best[7], bp), flush=True)
