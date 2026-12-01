"""H2a airtightness: for m with v2(m-1) in {3,4}, every label-multiset pair (Mh, Mg) with total rows <= R,
labels <= L: current-route margin E_route = Ecol_min(p,p') - n4*(2 - g4) (only label 4 is deficient);
for those with E_route < 1 compute the exact bucket margin (row-position sums + exact column DP)."""
import sys, itertools
exec(open('bucketdp.py').read())
from collections import Counter

def multisets(L, size):
    return list(itertools.combinations_with_replacement(range(1, L + 1), size))

def main(m, R, L):
    mu = 4 * m - 1
    g = {k: min_gain(m, k) for k in range(1, L + 1)}
    F = [0]
    for i in range(R + 5): F.append(F[-1] + v2(m - i))
    def ecol_min(p, pp):
        mn = None
        for j in range((p + 1) // 2, p + 1):
            if not (j <= p <= 2 * j): continue
            for jj in range((pp + 1) // 2, pp + 1):
                if not (jj <= pp <= 2 * jj): continue
                q = (j + jj + 1) // 2; r = (p + 1) // 2; rr = (pp + 1) // 2
                E = 3 * p // 2 + j + F[j] + 3 * pp // 2 + jj + F[jj] - (q + F[q] + F[r] + F[rr])
                mn = E if mn is None else min(mn, E)
        return mn
    nfail = 0; worst = None; shapes = Counter()
    for tot in range(1, R + 1):
        for a in range(0, tot + 1):
            b = tot - a
            for Mh in multisets(L, a):
                for Mg in multisets(L, b):
                    if (a, Mh) > (b, Mg) and False: pass
                    n4 = Mh.count(4) + Mg.count(4)
                    if n4 == 0: continue
                    Er = ecol_min(a, b) - n4 * (2 - g[4])
                    if Er >= 1: continue
                    nfail += 1
                    _, Eb, _ = evaluate(m, dict(Counter(Mh)), dict(Counter(Mg)), rows_exact=True)
                    shapes[(Mh.count(4), Mg.count(4))] += 1
                    if worst is None or Eb < worst[0]:
                        worst = (Eb, Mh, Mg, Er)
    print("m=%d v=%d rows<=%d labels<=%d: route-failing multisets: %d; min exact bucket E = %s; by (#4 in h, #4 in g): %s"
          % (m, v2(m - 1), R, L, nfail, worst, dict(sorted(shapes.items()))), flush=True)

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
