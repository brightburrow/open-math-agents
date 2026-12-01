"""n = 4m, m EVEN (n = 0 mod 8), m not a power of 2.  Numbers for dev/kraw/tasks/mac_m_even.md."""
import sys, itertools
exec(open('bucketdp.py').read())
from collections import Counter

def surveys(M):
    print("== item 1: leading term. Sum_S N_S(0) N_Sc(0) = C(2m,m) ((2m)!)^2 (N_zero holds for all m), so v2 = s2(m) + 2 v2((2m)!) = V exactly.")
    print("== item 2: deficient labels g(k) < 2 (k <= 24), exact min over rows; by a = v2(m), odd part c")
    seen = {}
    for m in range(6, M + 1, 2):
        if m & (m - 1) == 0: continue
        a = v2(m); c = m >> a
        g = {k: min_gain(m, k) for k in range(1, min(25, 4 * m - 1))}
        d = tuple(k for k in g if g[k] < 2)
        seen.setdefault(d, []).append((m, a, c, {k: g[k] for k in d}))
    for d, lst in sorted(seen.items(), key=lambda kv: -len(kv[1])):
        print("  deficient labels %s: %d values, e.g. %s" % (list(d), len(lst), lst[:6]))
    return seen

def col_check(m):
    """item 3: single-label column bucket vs closed form 2*C(2m,k+1)*C(2m-1,m-1) and E_col via true F."""
    ok = True
    for k in (1, 2, 3, 4, 5, 6, 8, 12):
        if k >= 2 * m: continue
        a = col_sum(m, {}, {k: 1}); b = (2 * comb(2 * m, k + 1) * comb(2 * m - 1, m - 1)) & MASK
        ok &= (a == b)
    F = [0]
    for i in range(30): F.append(F[-1] + v2(m - i))
    # G1: v2((2m)_p) = ceil(p/2) + F(ceil(p/2))
    def vdesc(n, k): return sum(v2(n - i) for i in range(k))
    g1 = all(vdesc(2 * m, p) == (p + 1) // 2 + F[(p + 1) // 2] for p in range(1, min(2 * m, 20) + 1))
    # G2: v2 C(2m-j-j', m-j) + v2 (2m)_{j+j'} = v2 C(2m,m) + F j + F j'
    g2 = True
    for j in range(0, min(m, 8) + 1):
        for jj in range(0, min(m, 8) + 1):
            if j + jj > 2 * m: continue
            lhs = (s2(m - j) + s2(m - jj) - s2(2 * m - j - jj)) + vdesc(2 * m, j + jj) if j + jj <= 2 * m else None
            rhs = (2 * s2(m) - s2(2 * m)) + F[j] + F[jj]
            # v2 C(a,b) = s2 b + s2 (a-b) - s2 a   (Kummer-free form)
            lhs = (s2(m - j) + s2(m - jj) - s2(2 * m - j - jj)) + vdesc(2 * m, j + jj)
            rhs = (s2(m) + s2(m) - s2(2 * m)) + F[j] + F[jj]
            g2 &= (lhs == rhs)
    return ok, g1, g2

def ecol_min_factory(m, R):
    F = [0]
    for i in range(R + 3): F.append(F[-1] + v2(m - i))
    def ecol_min(p, pp):
        mn = None
        for j in range((p + 1) // 2, p + 1):
            if j > m: continue
            for jj in range((pp + 1) // 2, pp + 1):
                if jj > m or not (j <= p <= 2 * j) or not (jj <= pp <= 2 * jj): continue
                q = (j + jj + 1) // 2; r = (p + 1) // 2; rr = (pp + 1) // 2
                E = 3 * p // 2 + j + F[j] + 3 * pp // 2 + jj + F[jj] - (q + F[q] + F[r] + F[rr])
                mn = E if mn is None else min(mn, E)
        return mn
    return ecol_min

def term_scan(m, R, L, exact_rows=True, maxfail=400):
    """all (Mh, Mg) with <= R rows, labels <= L: per-term route margin; for failures the exact bucket margin."""
    g = {k: min_gain(m, k) for k in range(1, min(L + 1, 4 * m - 1))}
    ecol = ecol_min_factory(m, R)
    nfail = 0; nbad = 0; worst = None; examples = []
    for tot in range(1, min(R, 2 * m) + 1):
        for a in range(0, tot + 1):
            b = tot - a
            em = ecol(a, b)
            if em is None: continue
            for Mh in itertools.combinations_with_replacement(range(1, L + 1), a):
                for Mg in itertools.combinations_with_replacement(range(1, L + 1), b):
                    if (a, Mh) > (b, Mg): continue    # symmetry h <-> g
                    Er = em + sum(g[k] - 2 for k in Mh) + sum(g[k] - 2 for k in Mg)
                    if Er >= 1: continue
                    nfail += 1
                    if nfail > maxfail:
                        continue
                    _, Eb, _ = evaluate(m, dict(Counter(Mh)), dict(Counter(Mg)), rows_exact=exact_rows)
                    if Eb < 1: nbad += 1
                    if worst is None or Eb < worst[0]: worst = (Eb, Mh, Mg, Er)
                    if len(examples) < 3: examples.append((Mh, Mg, Er, Eb))
    return nfail, nbad, worst, examples

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "survey":
        surveys(int(sys.argv[2]))
    elif mode == "col":
        for m in range(6, int(sys.argv[2]) + 1, 2):
            if m & (m - 1) == 0: continue
            ok, g1, g2 = col_check(m)
            if not (ok and g1 and g2): print("m=%d MISMATCH single=%s G1=%s G2=%s" % (m, ok, g1, g2))
        print("col check done up to", sys.argv[2])
    elif mode == "terms":
        m, R, L = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
        nf, nb, w, ex = term_scan(m, R, L)
        print("m=%d (a=%d, odd=%d) rows<=%d labels<=%d: route-failing=%d, exact-bucket<1: %d, min bucket %s, ex %s" % (m, v2(m), m >> v2(m), R, L, nf, nb, w, ex), flush=True)
