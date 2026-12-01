/* Exhaustive check of the coupled GM1 reduction.
   For odd i* < K and e in {1..L} U {4i*-2}: a_i = min(v2|i-i*|, e) for odd i != i*, a_{i*} = e,
   a_i = 0 for even i. Keep sequences satisfying P3 (a_i <= 4i - 2 for 1 <= i <= K).
   F(k) = sum_{i<k} a_i. E(j,j') = min_p[3p/2 - F(ceil p/2)] + min_p'[...] + j + F j + j' + F j'
   - q - F q, q = ceil((j+j')/2), over 0 <= j, j' < K, not both 0 (p in [j,2j]). GM1 <=> E >= 1. */
#include <stdio.h>
#include <stdlib.h>

static int v2(long x) { int v = 0; if (x == 0) return 99; while (!(x & 1)) { x >>= 1; v++; } return v; }

int main(int argc, char **argv) {
  int K = argc > 1 ? atoi(argv[1]) : 600;
  int L = 0; while ((1 << L) <= 2 * K) L++; L += 2;
  long *a = malloc(sizeof(long) * (K + 2)), *F = malloc(sizeof(long) * (K + 3));
  long *G = malloc(sizeof(long) * K), *W = malloc(sizeof(long) * K);
  long bestE = 1L << 40, bestIn = 1L << 40;
  int bi[5] = {0}, bin_[5] = {0};
  long configs = 0;
  for (int is = 1; is < K; is += 2) {
    for (int ei = 1; ei <= L + 1; ei++) {
      int e = ei <= L ? ei : 4 * is - 2;
      if (ei == L + 1 && e <= L) continue;
      if (e > 4 * is - 2) continue;
      int ok = 1;
      for (int i = 0; i <= K; i++) {
        if (i % 2 == 0) a[i] = 0;
        else if (i == is) a[i] = e;
        else { int d = v2(abs(i - is)); a[i] = d < e ? d : e; }
        if (i >= 1 && a[i] > 4 * i - 2) { ok = 0; break; }
      }
      if (!ok) continue;
      configs++;
      F[0] = 0;
      for (int i = 0; i <= K; i++) F[i + 1] = F[i] + a[i];
      for (int j = 0; j < K; j++) {
        long g = 1L << 40;
        for (int p = j; p <= 2 * j; p++) { long t = 3L * p / 2 - F[(p + 1) / 2]; if (t < g) g = t; }
        G[j] = g; W[j] = g + j + F[j];
      }
      for (int j = 0; j < K; j++)
        for (int jj = 0; jj < K; jj++) {
          if (j == 0 && jj == 0) continue;
          int q = (j + jj + 1) / 2;
          long E = W[j] + W[jj] - q - F[q];
          if (E < bestE) { bestE = E; bi[0] = is; bi[1] = e; bi[2] = j; bi[3] = jj; }
          if ((j > is || jj > is) && E < bestIn) { bestIn = E; bin_[0] = is; bin_[1] = e; bin_[2] = j; bin_[3] = jj; }
        }
    }
  }
  printf("K=%d: %ld (i*, e) configurations pass P3\n", K, configs);
  printf("min E overall = %ld at i*=%d e=%d j=%d j'=%d\n", bestE, bi[0], bi[1], bi[2], bi[3]);
  printf("min E with max(j,j') > i* = %ld at i*=%d e=%d j=%d j'=%d\n", bestIn, bin_[0], bin_[1], bin_[2], bin_[3]);
  if (bestE < 1) printf("GM1 VIOLATION\n");
  return 0;
}
