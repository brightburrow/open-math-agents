/* Exact per-term margin for n = 4m (m odd), term (h, g) with small label sets.
   T(h,g) = A_h A_g * sum_S N_S(h) N_Sc(g)
          = A_h A_g (2m-p)!(2m-p')! * sum_{psi, phi, disjoint images, <=2 rows per column}
               2^{|I|+|J|} wt(h,psi) wt(g,phi) C(2m-|I|-|J|, m-|I|)            (C1, C2)
   v(A_h) - v(A_0) = sum over labelled rows of gain(i,k) = k + v2 C(mu-k, 2i-k) - v2 C(mu, 2i);
   rows chosen adversarially (min gain per label, distinct rows assumed available).
   E = gains + v((2m-p)!) + v((2m-p')!) + v(sum) - 2 v((2m)!) - s2(m)   (need E >= 1).
   Sum computed mod 2^64 (v reported as >= 64 if it vanishes). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
static int s2(long x) { return __builtin_popcountl(x); }
static int v2C(long a, long b) { if (b < 0 || b > a) return 999; return s2(b) + s2(a - b) - s2(a); }
static int vfact(long n) { return (int)(n - s2(n)); }
static u64 Cm[512][512];
static int M2, mM;
static int Lh[4], Lg[4], ph, pg;
static int colh[4], colg[4], cnt[512];
static u64 total;
static void rec_g(int r, u64 acc, int nI, int nJ) {
  if (r == pg) { int I = nI, Jn = nJ;
    total += acc * Cm[M2 - I - Jn][mM - I]; return; }
  for (int c = 0; c < M2; c++) {
    if (cnt[c] >= 2 || cnt[c] < 0) continue;   /* cnt<0 marks a column used by psi */
    int newc = cnt[c] == 0;
    cnt[c]++;
    rec_g(r + 1, acc * Cm[c][Lg[r]] * (newc ? 2ULL : 1ULL), nI, nJ + newc);
    cnt[c]--;
  }
}
static int used_h[512];
static void rec_h(int r, u64 acc, int nI) {
  if (r == ph) {
    /* mark psi columns as forbidden for phi */
    for (int c = 0; c < M2; c++) if (used_h[c]) cnt[c] = -1;
    rec_g(0, acc, nI, 0);
    for (int c = 0; c < M2; c++) if (used_h[c]) cnt[c] = 0;
    return;
  }
  for (int c = 0; c < M2; c++) {
    if (used_h[c] >= 2) continue;
    int newc = used_h[c] == 0;
    used_h[c]++;
    rec_h(r + 1, acc * Cm[c][Lh[r]] * (newc ? 2ULL : 1ULL), nI + newc);
    used_h[c]--;
  }
}
int main(int argc, char **argv) {
  long m = atol(argv[1]); int KMAX = atoi(argv[2]); int PMAX = atoi(argv[3]); int ONLY = argc > 4 ? atoi(argv[4]) : 0;
  mM = (int)m; M2 = 2 * mM; long mu = 4 * m - 1;
  for (int a = 0; a < 512; a++) for (int b = 0; b < 512; b++) Cm[a][b] = (b == 0) ? 1 : (a == 0 ? 0 : Cm[a - 1][b - 1] + Cm[a - 1][b]);
  /* min gain per label */
  int gain[64];
  for (int k = 1; k <= KMAX; k++) {
    int g = 1 << 20;
    for (long i = (k + 1) / 2; i < 2 * m; i++) { int x = k + v2C(mu - k, 2 * i - k) - v2C(mu, 2 * i); if (x < g) g = x; }
    gain[k] = g;
  }
  int base = 2 * vfact(2 * m) + s2(m);
  printf("m=%ld v2(m-1)=%d  min row gains:", m, __builtin_ctzl(m - 1));
  for (int k = 1; k <= KMAX; k++) printf(" g%d=%d", k, gain[k]);
  printf("\n");
  int bestE = 1 << 20; char bw[128] = "";
  /* enumerate label multisets: h labels nondecreasing, g labels nondecreasing, p+p' in [1, PMAX] */
  for (int tot = 1; tot <= PMAX; tot++)
    for (ph = 0; ph <= tot; ph++) { pg = tot - ph;
      int idx[8]; for (int t = 0; t < tot; t++) idx[t] = 1;
      while (1) {
        int ok = 1;
        for (int t = 1; t < ph; t++) if (idx[t] < idx[t - 1]) ok = 0;
        for (int t = ph + 1; t < tot; t++) if (idx[t] < idx[t - 1]) ok = 0;
        if (ok && ONLY) { for (int t = 0; t < tot; t++) if (idx[t] != ONLY) ok = 0; }
        if (ok) {
          int gs = 0;
          for (int t = 0; t < ph; t++) { Lh[t] = idx[t]; gs += gain[idx[t]]; }
          for (int t = 0; t < pg; t++) { Lg[t] = idx[ph + t]; gs += gain[idx[ph + t]]; }
          total = 0; memset(used_h, 0, sizeof used_h); memset(cnt, 0, sizeof cnt);
          rec_h(0, 1, 0);
          int vs = total ? __builtin_ctzll(total) : 64;
          int E = gs + vfact(M2 - ph) + vfact(M2 - pg) + vs - base;
          if (E < bestE) { bestE = E; char *p = bw; p += sprintf(p, "h={"); for (int t = 0; t < ph; t++) p += sprintf(p, "%d,", Lh[t]); p += sprintf(p, "} g={"); for (int t = 0; t < pg; t++) p += sprintf(p, "%d,", Lg[t]); sprintf(p, "} gains=%d vsum=%d", gs, vs); }
          if (ONLY) printf("  r=%d (h%d+g%d) E=%d gains=%d vsum=%d\n", tot, ph, pg, E, gs, vs);
          if (0) printf("  E=%d  h={", E), ({ for (int t = 0; t < ph; t++) printf("%d,", Lh[t]); }), printf("} g={"), ({ for (int t = 0; t < pg; t++) printf("%d,", Lg[t]); }), printf("} gains=%d vsum=%d\n", gs, vs);
        }
        int t = tot - 1; while (t >= 0 && idx[t] == KMAX) { idx[t] = 1; t--; }
        if (t < 0) break; idx[t]++;
      }
    }
  printf("  min E = %d at %s\n", bestE, bw);
  return 0;
}
