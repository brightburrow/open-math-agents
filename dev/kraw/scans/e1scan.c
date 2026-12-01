/* E1 = E_col with the shifted F1 (a_0 := 0), i.e. E_col + v2(m), min over (p,j,p',j'), j,j' <= J.
   mode 1: actual even m in [6, MMAX]: a_i = v2(m - i).
   mode 2: model sequences: dominant even i* = 2A (A >= 1), e, a_i = min(v2|i - i*|, e) for even i != i*, 0 for odd i, a_{i*} = e,
           a_0 := 0 (shifted). Caps: P3e: a_i <= 4i - 2 + v2(i), Cap3: a_i <= 3i + 1 (i >= 1). */
#include <stdio.h>
#include <stdlib.h>
static int v2(long x) { int v = 0; if (x <= 0) return 99; while (!(x & 1)) { x >>= 1; v++; } return v; }
static long F[4000], W[4000];
static int s2l(long x) { return __builtin_popcountl(x); }
/* weight condition on mu = 4m-1: v2 C(mu,k) + 2 <= k + k%2 for 1 <= k <= bitlen+3 */
static int weight_ok(long m) { long mu = 4 * m - 1; int bl = 0; while ((1L << bl) <= mu) bl++;
  for (int k = 1; k <= bl + 3 && k <= mu; k++) { int v = s2l(k) + s2l(mu - k) - s2l(mu); if (v + 2 > k + k % 2) return 0; } return 1; }
static int cap_ok(long m, int c3) { for (int i = 1; i < 60 && i < m; i++) { int v = v2(m - i); if (c3 ? v > 3 * i + 1 : 0) return 0; } return 1; }
static int J;
static long minE1(int Jm, int *bj, int *bjj) {
  for (int j = 0; j <= Jm; j++) {
    if (j == 0) { W[0] = 0; continue; }
    long g = 1L << 40;
    for (int p = j; p <= 2 * j; p++) { long t = 3L * p / 2 - F[(p + 1) / 2]; if (t < g) g = t; }
    W[j] = g + j + F[j];
  }
  long best = 1L << 40;
  for (int j = 0; j <= Jm; j++) for (int jj = 0; jj <= Jm; jj++) {
    if (j == 0 && jj == 0) continue;
    int q = (j + jj + 1) / 2; long E = W[j] + W[jj] - q - F[q];
    if (E < best) { best = E; *bj = j; *bjj = jj; }
  }
  return best;
}
int main(int argc, char **argv) {
  int mode = atoi(argv[1]); J = atoi(argv[2]); int MMAX = atoi(argv[3]); int filt = argc > 5 ? atoi(argv[5]) : 0;
  if (mode == 1) {
    long worst = 1L << 40; long wm = 0; int wj = 0, wjj = 0; long cnt = 0;
    for (long m = 6; m <= MMAX; m += 2) {
      if ((m & (m - 1)) == 0) continue;
      if (filt >= 1 && !weight_ok(m)) continue;
      if (filt >= 2 && !cap_ok(m, 1)) continue;
      int Jm = J < m ? J : (int)m;
      F[0] = 0; for (int i = 0; i < Jm + 3; i++) F[i + 1] = F[i] + (i == 0 ? 0 : v2(m - i));
      int bj, bjj; long b = minE1(Jm, &bj, &bjj); cnt++;
      if (b < worst) { worst = b; wm = m; wj = bj; wjj = bjj; }
    }
    printf("mode1: %ld even non-power m <= %d, J=%d: min E1 = %ld at m=%ld (j=%d, j'=%d)\n", cnt, MMAX, J, worst, wm, wj, wjj);
  } else {
    int capmode = atoi(argv[4]);  /* 0: P3e, 1: Cap3 */
    long worst = 1L << 40; long nseq = 0; int wA = 0, we = 0, wj = 0, wjj = 0;
    for (int A = 1; A * 2 < J + 2; A++) {
      int is = 2 * A;
      for (int e = 1; e <= 4 * is + 2; e++) {
        if (e != 4 * is - 2 + v2(is) && e > 14 && e != 3 * is + 1 && e != 3 * is) continue;
        int ok = 1;
        for (int i = 0; i <= J + 2; i++) {
          long a;
          if (i == 0) a = 0;
          else if (i % 2) a = 0;
          else if (i == is) a = e;
          else { int d = v2(abs(i - is)); a = d < e ? d : e; }
          if (i == 0) { F[i + 1] = F[i]; continue; }
          long cap = capmode ? (3L * i + 1) : (4L * i - 2 + v2(i));
          if (a > cap) { ok = 0; break; }
          F[i + 1] = F[i] + a;
        }
        if (!ok) continue;
        F[0] = 0; F[1] = 0;
        for (int i = 1; i <= J + 2; i++) {
          long a = (i % 2) ? 0 : (i == is ? e : (v2(abs(i - is)) < e ? v2(abs(i - is)) : e));
          F[i + 1] = F[i] + a;
        }
        nseq++;
        int bj, bjj; long b = minE1(J, &bj, &bjj);
        if (b < worst) { worst = b; wA = A; we = e; wj = bj; wjj = bjj; }
      }
    }
    printf("mode2 (%s): %ld model sequences, J=%d: min E1 = %ld at i*=%d e=%d (j=%d, j'=%d)\n", capmode ? "Cap 3i+1" : "P3e 4i-2+v2(i)", nseq, J, worst, 2 * wA, we, wj, wjj);
  }
  return 0;
}
