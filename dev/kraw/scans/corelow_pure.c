/* PURE (case D < o-1, j <= i*): for all s0 < o and 1 <= K <= 8 s0 + 2,
   q + 1 + K + Pc(s0) + Pc(o-1-s0) + Pc(w'-1-s0) <= 3p/2 + j + 3p'/2 + j' + Pc(j''-1-s0)
   where Pc = Psic_K, o = u/2, w' = w/2, j'' = j/2, D = j'' - w' < o - 1.  (p' minimised separately: 3p'/2 + j' only.) */
#include <stdio.h>
#include <stdlib.h>
static int v2(long x) { int v = 0; while (x > 0 && !(x & 1)) { x >>= 1; v++; } return v; }
int main(int argc, char **argv) {
  int J = atoi(argv[1]), KMAX = atoi(argv[2]); int J0 = argc > 3 ? atoi(argv[3]) : 1;
  static long P[64][40000];
  for (int K = 1; K < 64; K++) { P[K < 63 ? K : 63][0] = 0; for (int t = 1; t < 40000; t++) { int x = 1 + v2(t); P[K < 63 ? K : 63][t] = P[K < 63 ? K : 63][t - 1] + (x < K ? x : K); } }
  long best = 1L << 40; int bw[12] = {0};
  for (int j = J0; j <= J; j++) for (int jj = 0; jj <= j && jj <= 12; jj++) {
    int pp = jj; /* minimises 3p'/2 */
    for (int p = j; p <= 2 * j; p++) {
      int r = (p + 1) / 2, q = (j + jj + 1) / 2, u = r < q ? r : q, w = r < q ? q : r;
      int o = u / 2, D = j / 2 - w / 2;
      if (o < 1 || !(D < o - 1)) continue;
      for (int s0 = (o > 3 ? o - 3 : 0); s0 < o; s0++)
        for (int K = (8 * s0 - 6 > 1 ? 8 * s0 - 6 : 1); K <= 8 * s0 + 2 && K <= KMAX; K++) {
          int okp = 1; for (int s = 0; s < s0; s++) { int x = 1 + v2(s0 - s); if ((x < K ? x : K) > 8 * s + 2) { okp = 0; break; } }
          if (!okp) continue;
          long L = q + 1 + K + P[K < 63 ? K : 63][s0] + P[K < 63 ? K : 63][o - 1 - s0] + P[K < 63 ? K : 63][w / 2 - 1 - s0];
          long best2 = 1L << 40;
          for (int p2 = jj; p2 <= 2 * jj; p2++) {
            int rr = (p2 + 1) / 2; long d2 = 0;
            for (int s = rr / 2; s < jj / 2; s++) { if (s == s0) d2 += K; else { int x = 1 + v2(s > s0 ? s - s0 : s0 - s); d2 += x < K ? x : K; } }
            long t = 3L * p2 / 2 + d2; if (t < best2) best2 = t; }
          long R = 3L * 0 + 3L * p / 2 + j + best2 + jj + P[K < 63 ? K : 63][j / 2 - 1 - s0];
          long E = R - L + 1; /* E >= 1 <=> L <= R */
          if (E < best) { best = E; bw[0] = p; bw[1] = j; bw[2] = pp; bw[3] = jj; bw[4] = u; bw[5] = w; bw[6] = o; bw[7] = D; bw[8] = s0; bw[9] = K; }
        }
    }
  }
  printf("J=%d KMAX=%d: min E = %ld at p=%d j=%d p'=%d j'=%d u=%d w=%d o=%d D=%d s0=%d K=%d\n", J, KMAX, best, bw[0], bw[1], bw[2], bw[3], bw[4], bw[5], bw[6], bw[7], bw[8], bw[9]);
  return 0;
}
