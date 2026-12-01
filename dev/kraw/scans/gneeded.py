"""A-free GC1 model near i* = 2A+1 for huge A (core_high_lo regime, j' small).
Profile v(s) = v2(A - s) for small s (s >= 0: odd index 2s+1 carries 1 + v(s); s < 0: t = A + |s|).
Primary e = 8A + 2 - G (G >= 0 = slack below the P3 cap at i*).
RHS - LHS = floor(3p0/2) + j0 - 4 - 2Bq - kap + G + floor(3p'/2) + j' - 1 - Psi(Bq) - Psi(Br)
            + Delta(b) + Mlow(j'//2) - Mlow(r'//2),   p = 4A + p0, j = 4A + j0, b = (j0 - 2)//2.
G_needed(profile) = max(0, -min over configs of (RHS - LHS at G = 0))."""
import sys

def v2(x):
    return (x & -x).bit_length() - 1

def Psi(B):
    return sum(1 + v2(t) for t in range(1, B + 1))

def gneeded(v, JP=30, P0=40):
    # v: dict s -> v2(A - s) for s in [-W, W]
    def mlow(x):
        return sum(1 + v[s] for s in range(x))
    def delta(b):
        if b >= 0:
            return sum(1 + v[-x] for x in range(1, b + 1))
        return -sum(1 + v[s] for s in range(0, -b))
    worst = None
    for jj in range(0, JP + 1):
        side = min(3 * pp // 2 - mlow(((pp + 1) // 2) // 2) for pp in range(jj, 2 * jj + 1)) + jj + mlow(jj // 2)
        for p0 in range(3, P0 + 1):
            Br = ((p0 + 1) // 2 - 2) // 2
            for j0 in range(-P0, p0 + 1):
                Qo = (j0 + jj + 1) // 2
                if Qo < 2:
                    continue
                Bq, kap = (Qo - 2) // 2, (Qo - 2) % 2
                val = 3 * p0 // 2 + j0 - 4 - 2 * Bq - kap - 1 - Psi(Bq) - Psi(Br) + delta((j0 - 2) // 2) + side
                if worst is None or val < worst[0]:
                    worst = (val, p0, j0, jj)
    return max(0, -worst[0]), worst

W = 60
def spike_profile(ss, V, low=0, L=0):
    # A = ss + 2^(V-1) * odd  (v(ss) = V - 1), plus optional extra low bits ignored beyond spike structure
    v = {}
    for s in range(-W, W + 1):
        v[s] = V - 1 if s == ss else min(v2(abs(s - ss)), V - 1)
    return v

if __name__ == "__main__":
    for ss in range(0, 9):
        row = []
        for V in range(1, 8 * ss + 3):
            g, w = gneeded(spike_profile(ss, V))
            row.append((V, g))
        nz = [(V, g) for V, g in row if g > 0]
        print("s*=%d (P3 cap V <= %d): first V with G_needed>0: %s ; at cap: G_needed=%d" %
              (ss, 8 * ss + 2, nz[0] if nz else None, row[-1][1]), flush=True)
