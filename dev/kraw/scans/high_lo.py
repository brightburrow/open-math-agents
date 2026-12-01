"""Adversarial check of core_high_lo (u >= 2A+2, j' <= 2A+1) with the exact model Fm, huge A.
Fm(k) = Mlow(k/2) (k <= 2A+1),  P(A) + e + Psic_e((k-2A-2)/2) (k >= 2A+2),  P(A) = Psic_e(A).
Families: (i) A + Bq + 1 = 2^K; (ii) A = c + 2^N*odd (P3 spike); (iii) A small exhaustive.
E = RHS - LHS + ... ; GC1 needs E >= 1 where E = 3p/2+j+Fm j+3p'/2+j'+Fm j' - (q+Fm q+Fm r+Fm r')."""
import sys

def v2(x):
    return (x & -x).bit_length() - 1 if x else 10**9

def psic(K, x):
    s = x
    k = 1
    while k <= K - 1 and (x >> k):
        s += x >> k
        k += 1
    return s

def p3ok(A, e):
    for s in range(0, min(A, 80)):
        if min(1 + v2(A - s), e) > 8 * s + 2:
            return False
    return True   # beyond s = 80: v2(A-s) <= bitlen(A) < 8s+2 for bitlen < 640

best = [None]
def check(A, e, tag, Bqs=range(0, 41), Rwin=30, JJ=6):
    if not p3ok(A, e):
        return
    PA = psic(e, A)
    def Fm(k):
        if k <= 2 * A + 1:
            return sum(min(1 + v2(A - s), e) for s in range(k // 2)) if k // 2 < 200 else None
        return PA + e + psic(e, (k - 2 * A - 2) // 2)
    # j'-side: for each j' best over p' of 3p'/2 - Fm(r') ; plus j' + Fm(j')
    side = {}
    for jj in range(0, JJ + 1):
        b = min(3 * pp // 2 - Fm((pp + 1) // 2) for pp in range(jj, 2 * jj + 1))
        side[jj] = b + jj + Fm(jj)
    for Bq in Bqs:
        for kap in (0, 1):
            q = 2 * A + 2 + 2 * Bq + kap
            for jj in range(0, JJ + 1):
                for j in (2 * q - jj - 1, 2 * q - jj):
                    if j < jj or (j + jj + 1) // 2 != q:
                        continue
                    Fj = Fm(j); Fq = Fm(q)
                    rs = set(range(2 * A + 2, min(j, 2 * A + 2 + Rwin) + 1)) | set(range(max(2 * A + 2, j - Rwin), j + 1))
                    for r in rs:
                        for p in (2 * r - 1, 2 * r):
                            if not (j <= p <= 2 * j) or (p + 1) // 2 != r:
                                continue
                            if min(r, q) < 2 * A + 2:
                                continue
                            E = 3 * p // 2 + j + Fj + side[jj] - (q + Fq + Fm(r))
                            if best[0] is None or E < best[0][0]:
                                best[0] = (E, tag, A, e, p, j, jj, Bq, kap)

# (i) A + Bq0 + 1 = 2^K
for K in range(6, 62):
    for Bq0 in range(0, 41):
        A = 2 ** K - Bq0 - 1
        for e in (8 * A + 2, 1, 2, 3, 4, 6, 9):
            check(A, e, "pow2", Bqs=range(max(0, Bq0 - 3), Bq0 + 4))
    print("K", K, "best so far", best[0], flush=True) if K % 10 == 0 else None
# (ii) spikes
for c in range(0, 25):
    for N in (8 * c + 1, 40):
        A = c + 2 ** N * 3
        for e in (8 * A + 2, 8 * c + 2, 3):
            check(A, e, "spike")
# (iii) small A
for A in range(0, 130):
    for e in sorted(set([1, 2, 3, 4, 5, 6, 8, 8 * A + 2])):
        if e <= 8 * A + 2:
            check(A, e, "small", Bqs=range(0, 20), Rwin=40)
print("min E (needs >= 1):", best[0])
