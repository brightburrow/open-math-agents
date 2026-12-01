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
    def g(k): return k + (k & 1) - v2C(mu, k)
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
    names = ["base", "V1", "V2a", "V1+V2a", "V1+V2b"] + ["cap%d+tau" % c for c in range(0, 8)] + ["cap%d+tca" % c for c in range(0, 8)]
    best = {n: (10**9, None) for n in names}; nshapes = 0
    def rec(start, rows, cur):
        nonlocal nshapes
        if cur:
            nshapes += 1
            blocks = tuple(cur); t_ = len(blocks)
            tau = 10**9
            for mask in range(1, 1 << t_):
                sub = [blocks[i] for i in range(t_) if (mask >> i) & 1]
                for t in support_block(sub): tau = min(tau, vt(t))
            labs = [k for b in blocks for k in b]; K = sum(labs); kmin = min(labs)
            tca = min(vt(t) for t in range(1, K + 1))
            tcb = min(vt(t) for t in range(kmin, K + 1))
            rowdef = sum(g(k) - 2 for k in labs)
            for sides in range(1 << t_):
                p = pp = j = jj = 0
                for bi, b in enumerate(blocks):
                    if (sides >> bi) & 1: pp += len(b); jj += 1
                    else: p += len(b); j += 1
                if j > m or jj > m: continue
                Ec = Ecol(p, j, pp, jj)
                vals = {"base": Ec + rowdef + tau, "V1": Ec + tau, "V2a": Ec + rowdef + tca,
                        "V1+V2a": Ec + tca, "V1+V2b": Ec + tcb}
                for c_ in range(0, 8):
                    rc = sum(min(g(k) - 2, c_) for k in labs)
                    vals["cap%d+tau" % c_] = Ec + rc + tau
                    vals["cap%d+tca" % c_] = Ec + rc + tca
                for n_, v in vals.items():
                    if v < best[n_][0]: best[n_] = (v, (blocks, sides, "tau=%d tca=%d tcb=%d Ecol=%d rowdef=%d" % (tau, tca, tcb, Ec, rowdef)))
        for ti in range(start, len(types)):
            ty = types[ti]
            if rows + len(ty) > R: continue
            cur.append(ty); rec(ti, rows + len(ty), cur); cur.pop()
    rec(0, 0, [])
    return a, nshapes, best

if __name__ == "__main__":
    L = int(sys.argv[1]); R = int(sys.argv[2])
    for m in [int(x) for x in sys.argv[3:]]:
        a, ns, best = run(m, L, R)
        print("m=%d (a=%d) labels<=%d rows<=%d: %d shapes; min LHS: %s" % (m, a, L, R, ns, {k: v[0] for k, v in best.items()}), flush=True)
        okcap = [c for c in range(0, 8) if best["cap%d+tau" % c][0] >= 1]
        okcap2 = [c for c in range(0, 8) if best["cap%d+tca" % c][0] >= 1]
        print("    smallest per-row cap c with min(g-2,c): exact tau -> %s ; tau_crude -> %s" % (okcap[:1], okcap2[:1]), flush=True)
