/* n = 4m, m ≡ 1 (mod 8) (n ≡ 4 mod 32).  mu = n - 1.
   Row gain for label k on row 2i: k + v2 C(2i,k) - v2 C(mu,k)  >=  g(k) := k + [k odd] - v2 C(mu,k)
   (min over rows, Lucas). gmin = min_k g(k), argmin k.
   Column margin (GM1, true F = v2 (m)_k): Ecol = floor(3p/2)+j+F j + floor(3p'/2)+j'+F j' - q - F q - F r - F r'
   (old proof needs Ecol >= 1 with gain >= 2 per labelled row). Total margin with worst rows:
   Etot = Ecol + (p + p')(gmin - 2) — necessary to be >= 1 for the per-term route.
   Prints per m: v2(m-1), gmin (and k), min Etot over j, j' <= J. */
#include <stdio.h>
#include <stdlib.h>
static int v2(long x) { int v = 0; if (x <= 0) return 0; while (!(x & 1)) { x >>= 1; v++; } return v; }
static int pc(long x) { return __builtin_popcountl(x); }
int main(int argc, char **argv) {
  long M = atol(argv[1]); int J = atoi(argv[2]); int verbose = argc > 3;
  long F[5000];
  int hist_v[40] = {0}, bad_v[40] = {0}; long worst = 1L << 40; long wm = 0;
  for (long m = 9; m < M; m += 8) {
    long n = 4 * m, mu = n - 1;
    /* gmin: v2 C(mu,k) = s2(k) + s2(mu-k) - s2(mu) <= bitlen, so only k <= bitlen + 3 matter */
    int bl = 0; while ((1L << bl) <= mu) bl++;
    long gmin = 1L << 40; int kmin = 0;
    for (int k = 1; k <= bl + 3 && k <= mu; k++) {
      long g = k + (k & 1) - (pc(k) + pc(mu - k) - pc(mu));
      if (g < gmin) { gmin = g; kmin = k; }
    }
    int K = J < m ? J : (int)m;
    F[0] = 0; for (int i = 0; i < K + 2; i++) F[i + 1] = F[i] + v2(m - i);
    long d = gmin - 2;
    /* G[j] = min over p in [j,2j] of floor(3p/2) - F[ceil(p/2)] + p*d ; W[j] = G[j] + j + F[j] */
    static long W[5000];
    for (int j = 0; j <= K; j++) {
      long g = 1L << 40;
      for (int p = j; p <= 2 * j; p++) { long t = 3L * p / 2 - F[(p + 1) / 2] + (long)p * d; if (t < g) g = t; }
      W[j] = g + j + F[j];
    }
    long best = 1L << 40;
    for (int j = 0; j <= K; j++) for (int jj = 0; jj <= K; jj++) {
      if (j == 0 && jj == 0) continue;
      int q = (j + jj + 1) / 2; long E = W[j] + W[jj] - q - F[q];
      if (E < best) best = E;
    }
    int vv = v2(m - 1); if (vv > 39) vv = 39;
    hist_v[vv]++; if (best < 1) bad_v[vv]++;
    if (best < worst) { worst = best; wm = m; }
    if (verbose && m < 2000) printf("m=%ld v2(m-1)=%d gmin=%ld (k=%d) minEtot=%ld\n", m, v2(m - 1), gmin, kmin, best);
  }
  printf("m < %ld, m = 1 mod 8, windows <= %d: worst min Etot = %ld at m = %ld\n", M, J, worst, wm);
  printf("by v2(m-1): count / count with min Etot < 1\n");
  for (int v = 3; v < 40; v++) if (hist_v[v]) printf("  v=%d: %d / %d\n", v, hist_v[v], bad_v[v]);
  return 0;
}
