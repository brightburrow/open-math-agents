"""Scan n = 12, 20, 28 (mod 32), n < N, for failures of the weight condition
   v2 C(n-1, l) + 2 <= l + l % 2   for all 1 <= l <= n-1.
v2 C(mu, l) = s2(l) + s2(mu - l) - s2(mu) <= bit length of mu, so only l <= bitlen + 2 can fail."""
import sys
from collections import Counter

N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7


def s2(x):
    return x.bit_count()


def v2(x):
    return (x & -x).bit_length() - 1


fails = []
by_l = Counter()
total = 0
for n in range(12, N, 4):
    if n % 8 != 4 or n % 32 == 4:
        continue
    total += 1
    mu = n - 1
    smu = s2(mu)
    lmax = min(mu, mu.bit_length() + 3)
    bad = []
    for l in range(1, lmax + 1):
        v = s2(l) + s2(mu - l) - smu
        if v + 2 > l + l % 2:
            bad.append((l, v))
    if bad:
        pow2 = (n + 4) & (n + 3) == 0
        # t in 1..2*l_max with the largest v2(n - t): the "near power of 2" signature
        t_best = max(range(1, 33), key=lambda t: v2(n - t))
        fails.append((n, bad, pow2, t_best, v2(n - t_best)))
        by_l[bad[0][0]] += 1

print(f"n < {N}: {total} values with n = 12, 20, 28 mod 32; {len(fails)} fail the weight condition")
print(f"  of which n + 4 is a power of 2: {sum(1 for f in fails if f[2])}")
print("  first failing label l -> count:", dict(sorted(by_l.items())))
print("  by residue mod 32:", dict(Counter(f[0] % 32 for f in fails)))
print("  n, failing (l, v2 C), argmax_t v2(n-t) over t<=32, that v2:")
for f in fails[:60]:
    print("   ", f[0], f[1], "t=%d v2=%d" % (f[3], f[4]), "(2^a-4)" if f[2] else "")
# characterise: does every failure have n - t divisible by a large power of 2 for small t?
print("  min over failures of v2(n - t_best):", min((f[4] for f in fails), default=None))
print("  t_best values:", dict(Counter(f[3] for f in fails)))
