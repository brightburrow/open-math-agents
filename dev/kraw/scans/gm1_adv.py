"""Adversarial check of GM1 (margin_gen) with the true F, for odd m with one large a_{i*}.
m = i* + 2^(4 i* - 2) * k, k odd  (so v2(m - i*) = 4 i* - 2, the most P3 allows), P3 checked directly.
E(j, j') = min_p [3p/2 - F(ceil p/2)] + min_p' [...] + j + F j + j' + F j' - q - F q, q = ceil((j+j')/2);
GM1 says E >= 1 (when p + p' > 0)."""
import sys

J = int(sys.argv[1]) if len(sys.argv) > 1 else 600


def v2(x):
    return (x & -x).bit_length() - 1


def P3(m):
    return all(v2(m - i) <= 4 * i - 2 for i in range(1, min(m, 2 * J + 50)))


def minE(m):
    K = J + 2
    F = [0]
    for i in range(K):
        F.append(F[-1] + v2(m - i))
    G = []  # G[j] = min over j <= p <= 2j of 3p//2 - F[(p+1)//2]; for j = 0 only p = 0
    for j in range(J + 1):
        G.append(min(3 * p // 2 - F[(p + 1) // 2] for p in range(j, 2 * j + 1)))
    # p = 0 only when j = 0; GM1 needs p + p' > 0, so exclude j = j' = 0
    best = None; best_in = None
    for j in range(J + 1):
        for jj in range(J + 1):
            if j == 0 and jj == 0:
                continue
            q = (j + jj + 1) // 2
            E = G[j] + G[jj] + j + F[j] + jj + F[jj] - q - F[q]
            if best is None or E < best[0]:
                best = (E, j, jj)
            if max(j, jj) > ISTAR and (best_in is None or E < best_in[0]):
                best_in = (E, j, jj)
    return best, best_in


results = []; inside = []
ISTAR = 0
def ISTAR_SET(x):
    global ISTAR; ISTAR = x
for istar in range(1, J + 2, 2):
    for k in (1, 3, 5, 7):
        m = istar + 2 ** (4 * istar - 2) * k
        if m < J or not P3(m):
            continue
        ISTAR_SET(istar)
        (E, j, jj), bi = minE(m)
        results.append((E, istar, k, j, jj))
        inside.append((bi[0], istar, k, bi[1], bi[2]) if bi else None)
        break
results.sort()
print(f"J = {J}: {len(results)} adversarial m tested (i* odd <= J+1, first k in 1,3,5,7 passing P3)")
print("min E:", results[:8])
ins = sorted(x for x in inside if x)
print("min E with max(j,j') > i* (dominant index inside the window):", ins[:8])
if results and results[0][0] < 1:
    print("GM1 VIOLATION")
