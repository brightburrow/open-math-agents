/* core_low remaining cases: u <= i*, NOT (j <= i* and o-1 <= D), D = j/2 - w/2, o = u/2.
   Exact model: Fm(k) = M[k/2] for k <= 2A+1, else M[A] + e + G[(k-2A-2)/2].
   Sequences: (S) small A <= AMAX exhaustive, e = 1 .. maxv+2 (and 8A+2), hP3low checked for all s < A;
              (H) huge A = c + 2^N * odd, N in {14, 8c+1 if > 14}: m_s = min(1 + min(v2|s-c|, N), e),
                  m_c = min(1 + N, e); hP3low checked on the window (beyond it e <= 8c+2 <= 8s+2).
   Report min E (needs >= 1) with s0 = argmax_{s<o} v2(A-s) and whether s0 in [r'/2, j'/2). */
#include <stdio.h>
#include <stdlib.h>
#define W 200
static int v2(long x) { int v = 0; if (x <= 0) return 99; while (!(x & 1)) { x >>= 1; v++; } return v; }
static int J;
static long bests[4] = {1L<<40,1L<<40,1L<<40,1L<<40}; static char wh[4][300];
static int nseq = 0;

static void run(const char *tag, long Arep, int huge, int A, int e, int *vv /* v2(A-s) for s<W */, int *m) {
  long M[W + 2]; M[0] = 0; for (int s = 0; s < W; s++) M[s + 1] = M[s] + m[s];
  long G[W + 2]; G[0] = 0; for (int t = 0; t < W; t++) { int x = 1 + v2(t + 1); G[t + 1] = G[t] + (x < e ? x : e); }
  #define FM(k) ((huge || (k) <= 2 * A + 1) ? M[(k) / 2] : (M[A] + e + G[((k) - 2 * A - 2) / 2]))
  nseq++;
  for (int j = 1; j <= J; j++)
    for (int jj = 0; jj <= j; jj++) {
      long bp = 1L << 40; int bpp = 0;
      for (int pp = jj; pp <= 2 * jj; pp++) { long t = 3L * pp / 2 - FM((pp + 1) / 2); if (t < bp) { bp = t; bpp = pp; } }
      for (int p = j; p <= 2 * j; p++) {
        int r = (p + 1) / 2, q = (j + jj + 1) / 2, rr = (bpp + 1) / 2;
        int u = r < q ? r : q, w = r < q ? q : r;
        if (!huge && u > 2 * A + 1) continue;
        int o = u / 2, D = j / 2 - w / 2;
        int jle = huge || j <= 2 * A + 1;
        int om1 = o > 0 ? o - 1 : 0;
        if (jle && om1 <= D) continue;               /* covered by CL3 */
        long E = 3L * p / 2 + j + FM(j) + bp + jj + FM(jj) - q - FM(q) - FM(r);
        int cat = jle ? (huge ? 2 : 0) : 1; if (jle && (rr / 2 < jj / 2)) { /* s0 placement split for D<o-1 */ }
        int c2 = cat;
        for (int pass = 0; pass < 2; pass++) {
        int ccat = pass == 0 ? c2 : 3;
        if (pass == 1) {
          if (!jle || o == 0) break;
          int s0b = 0, bvb = -1; for (int s = 0; s < o; s++) if (vv[s] > bvb) { bvb = vv[s]; s0b = s; }
          if (!((rr / 2 <= s0b) && (s0b < jj / 2))) break;
        }
        if (E < bests[ccat]) {
          bests[ccat] = E;
          int s0 = 0, bv = -1; for (int s = 0; s < o; s++) if (vv[s] > bv) { bv = vv[s]; s0 = s; }
          int in = (o > 0) && (rr / 2 <= s0) && (s0 < jj / 2);
          snprintf(wh[ccat], sizeof wh[ccat], "%s A=%ld e=%d p=%d j=%d p'=%d j'=%d | u=%d w=%d o=%d D=%d | s0=%d (v2=%d, m=%d) %s [r'/2,j'/2)=[%d,%d)",
                   tag, Arep, e, p, j, bpp, jj, u, w, o, D, s0, bv, o > 0 ? m[s0] : -1, in ? "IN" : "not in", rr / 2, jj / 2);
        }
        }
      }
    }
}

int main(int argc, char **argv) {
  int AMAX = atoi(argv[1]); J = atoi(argv[2]); int CMAX = atoi(argv[3]);
  int vv[W], m[W];
  /* (S) small A */
  for (int A = 0; A <= AMAX; A++) {
    int maxv = 0; for (int s = 0; s < W && s < A; s++) { int x = v2(A - s); if (x > maxv) maxv = x; }
    for (int e = 1; e <= 8 * A + 2; e++) {
      if (e > maxv + 2 && e != 8 * A + 2) continue;
      int ok = 1;
      for (int s = 0; s < A; s++) { int x = 1 + v2(A - s); int ms = x < e ? x : e; if (ms > 8 * s + 2) { ok = 0; break; } }
      if (!ok) continue;
      for (int s = 0; s < W; s++) { vv[s] = s < A ? v2(A - s) : -1; int x = 1 + vv[s]; m[s] = s < A ? (x < e ? x : e) : 0; }
      run("S", A, 0, A, e, vv, m);
    }
  }
  /* (H) huge A = c + 2^N * odd */
  for (int c = 0; c <= CMAX; c++) {
    int Ns[2] = {14, 8 * c + 1}; int nN = 8 * c + 1 > 14 ? 2 : 1;
    for (int a = 0; a < nN; a++) {
      int N = Ns[a];
      for (int e = 1; e <= N + 2; e++) {
        if (e > 16 && e != 8 * c + 2 && e != N + 1 && e != N + 2) continue;
        int ok = 1;
        for (int s = 0; s < W; s++) {
          vv[s] = (s == c) ? N : (v2(abs(s - c)) < N ? v2(abs(s - c)) : N);
          int x = 1 + vv[s]; m[s] = x < e ? x : e;
          if (m[s] > 8 * s + 2) { ok = 0; break; }
        }
        if (!ok) continue;
        if (e > 8 * c + 2 && e > 16) continue;
        run("H", c, 1, 1 << 20, e, vv, m);
      }
    }
  }
  const char *nm[4] = {"D<o-1, j<=i*, small A", "j > i* (small A)", "D<o-1, huge A (spike)", "D<o-1 with s0 IN [r'/2, j'/2) (any A)"};
  printf("sequences tested: %d, J=%d\n", nseq, J);
  for (int k = 0; k < 4; k++) printf("[%s] min E = %ld\n   at %s\n", nm[k], bests[k], wh[k]);
  return 0;
}
