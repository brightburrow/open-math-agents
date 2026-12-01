"""Even-m double spike, closed-form model.  m = 2A + 2^e * odd (primary dominant at even i* = 2A, height e),
secondary spike at even index 2*ss: A = ss + 2^(V-1)*odd', height V = 1 + v2(A - ss) <= e.
a_{2s} = min(1 + v2(A - s), e) (s >= 1; shifted a_0 := 0), a_odd = 0.  F'(k) = sum_{i=1}^{k-1} a_i.
Closed form: x = (k-1)//2; x <= A-1: Psic(A-1) - Psic(A-1-x); else Psic(A-1) + e + Psic(x-A)."""
import sys
def v2(x): return (x & -x).bit_length() - 1 if x else 10**9
def psic(K, n):
    if n <= 0: return 0
    s = n; k = 1
    while k <= K - 1 and (n >> k):
        s += n >> k; k += 1
    return s

def E1min(A, e, extra=40):
    PA = psic(e, A - 1)
    def Fp(k):
        if k <= 1: return 0
        x = (k - 1) // 2
        if x <= A - 1: return PA - psic(e, A - 1 - x)
        return PA + e + psic(e, x - A)
    scales = [0, A, 2 * A, 3 * A, 4 * A]
    def cl(c, lo, hi): return range(max(1, c + lo), c + hi + 1)
    def Wj(j):
        if j == 0: return 0
        best = None
        cands = set(range(j, min(2 * j, j + extra) + 1)) | set(range(max(j, 2 * j - extra), 2 * j + 1))
        for c in scales:
            for r in range(max(1, c - extra), c + extra + 1):
                for p in (2 * r - 1, 2 * r):
                    if j <= p <= 2 * j: cands.add(p)
        for p in cands:
            t = 3 * p // 2 - Fp((p + 1) // 2)
            if best is None or t < best: best = t
        return best + j + Fp(j)
    js = set()
    for c in scales:
        js |= set(range(max(0, c - extra), c + extra + 1))
    js = sorted(js)
    W = {j: Wj(j) for j in js}
    best = None
    for j in js:
        for jj in js:
            if jj > j: continue
            if j == 0 and jj == 0: continue
            if jj > extra and jj not in range(max(0, A - extra), A + extra + 1) and jj not in range(2 * A - extra, 2 * A + extra + 1): pass
            q = (j + jj + 1) // 2
            E = W[j] + W[jj] - q - Fp(q)
            if best is None or E < best[0]: best = (E, j - 2 * A if j > A else j, jj if jj <= extra else jj - 2 * A)
    return best

def capw(i): return 4 * i - 2 + v2(i)
def cap3(i): return 3 * i + 1

if __name__ == "__main__":
    rows = []
    for ss in range(1, 5):
        for V in range(1, capw(2 * ss) + 1):
            for odd in (1,):
                A = ss + (2 ** (V - 1)) * odd
                if v2(A - ss) != V - 1: continue
                for tag, e in (("cap_w", capw(2 * A)), ("cap3", cap3(2 * A)), ("V+1", V + 1), ("V+8", V + 8)):
                    if e < V: continue
                    b = E1min(A, e)
                    rows.append((b[0], ss, V, tag, A.bit_length(), b[1], b[2]))
    rows.sort()
    print("lowest E1 (E1, ss, V, e-tag, bitlen A, j-2A, j'):")
    for r in rows[:14]: print("  ", r)
    for tag in ("cap_w", "cap3", "V+1", "V+8"):
        sub = [r for r in rows if r[3] == tag]
        print("  e=%s: min E1 = %d (ss, V) = %s" % (tag, min(r[0] for r in sub), min(sub)[1:3]))
    # which (ss, V) fail with e = cap3 (resp. cap_w)
    for tag in ("cap3", "cap_w"):
        bad = [(r[1], r[2]) for r in rows if r[3] == tag and r[0] < 1]
        print("  failing (ss,V) with e=%s: %s" % (tag, bad[:20]))
