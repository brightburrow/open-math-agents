# Brief: A397445, step `oeis-a397445.R1.H1.R1.H1.R1.H2`, n ≡ 4 (mod 32)

Self-contained brief for an independent attempt. Repo: brightburrow/open-math-agents, branch `claude/kraw-2adic`.

## Statement
`∀ n, 4 < n → n % 32 = 4 → (krawtchouk n).permanent ≠ 0`, where `krawtchouk n` is the n×n matrix
`K_n(i, j) = Σ_k (−1)^k C(j, k) C(n−1−j, i−k)` (definition: `OMA.S_oeis_a397445.krawtchouk`, statement file
`statements/oeis-a397445.lean`). It is H2 of the reduction `reductions/oeis-a397445.R1.H1.R1.H1.R1.lean` (PR #164013,
open upstream). Its parent's other hypotheses are n = 2^a − 4 (proved) and n ≡ 12, 20, 28 mod 32 (mostly proved).
Write n = 4m. Then m ≡ 1 (mod 8), m is odd, and v := v2(m − 1) ≥ 3.

## Proven tools (Lean, dev/kraw/KrawDev, all sorry-free)
* `OMA.R_oeis_a397445_R1_H1_R1.paired_blocks_cert` (merged upstream): per K_{4m} = ±Σ_{|S|=m} N_S(h)·N_{Sᶜ}(g)
  structure. Every K entry expands in the binomial basis, `K_n(i,j) = Σ_k Rn(n,i,k)·C(j,k)` (Basis.lean,
  `Rn n i k = (−2)^k C(n−1−k, i−k)`).
* Half-matrix regrouping (ColumnExpansion, ColumnRegroup, SubsetSum): the sum becomes, per pair of label functions
  (h, g) on the 2m even rows, `2^{j+j′}(2m−p)!(2m−p′)! wt wt′ C(2m−j−j′, m−j)` over column placements.
  Here p, p′ = labelled rows and j, j′ = columns used.
* The leading all-zero term has valuation exactly V = 2 v2((2m)!) + s2(m) (any m).
* Row side (`RowGain.Rn_gain`): v2 Rn(n, 2i, k) ≥ v2 C(n−1, 2i) + g(k), g(k) = k + [k odd] − v2 C(n−1, k).
* Column side, termwise (odd m): every non-leading term has valuation ≥ V + 1 iff
  E = Σ_sides [⌊3p/2⌋ + j + F(j) − F(⌈p/2⌉)] − ⌈(j+j′)/2⌉ − F(⌈(j+j′)/2⌉) + Σ_rows (g(k) − 2) ≥ 1,
  with F(k) = v2(m(m−1)…(m−k+1)). The termwise proof (GenMargin/Coupled/CoreLow/CoreHigh) gives
  E_col ≥ 1 assuming g ≥ 2 for every label (the weight condition) plus a cap v2(m−i) ≤ 3i+1 (odd i ≥ 7).
* Exact column sums (DistinctSum.lean, Shapes.lean, built for even m but parity-free): for any (h, g) and fixed (j, j′),
  2^{τ} divides Σ_{ψ,φ} wt·wt′, τ = min_{lo ≤ t ≤ K} v2 C(2m, t+1), lo = min label, K = Σ labels. The proof expands each
  column weight in the C(c, t) basis and uses Σ_{c<2m} C(c,t) = C(2m, t+1) with Möbius-style peeling.

## Where the current argument breaks for n ≡ 4 mod 32
* Label 4 is deficient for EVERY such n: v2 C(n−1, 4) = v (C(n−1,3) is odd and v2(n−4) = v + 2), so g(4) = 4 − v ≤ 1.
  The weight condition fails, so the termwise route is dead: Etot < 1 for every m ≡ 1 mod 8 below 2·10^4,
  min −1 at v = 3, and down to −6309 at m = 16385.
* A single label-4 row is rescued exactly: the column sum gives Σ_{c<2m} C(c,4) = C(2m,5), with v2 = v, so its margin is
  (4 − v) − 1 + v = 3 for every v.
* Multisets of label-4 rows, with exact row sums AND exact column sums per label multiset (scans/bucket_r40.py,
  bucketdp.py, h2a_air.py; corrected for a multiplicity bug): the bucket margin is ≥ 1 for v = 3 (min 6 at r = 2;
  m = 9, 25, 57). It FAILS for v = 4 (min −1 at r = 16 label-4 rows on one side; m = 17, 49) and for v ≥ 5
  (−33 at m = 33, r = 32; −78 at m = 65, r = 40). Each extra label-4 row costs about v − 3 net (the row side loses
  v − 4 per row, the column gains about +1).
* So any per-label-multiset 2-adic bound fails for v ≥ 4. A proof needs cancellation across multisets or across the
  S-sum, a different decomposition (another pairing or block structure), or a different prime.

## Row-sum structure (useful if you pursue exact sums)
Row bucket for a label multiset M: v2(row) − v2(A₀) = Σ_{k∈M}(k − v2 C(μ,k)) + v2 R′(M), with
R′(M) = Σ over injective row assignments ∏ C(2i_r, k_r). For M = {4^r}: R′ = r!·e_r(y), y_i = C(2i,4). Numerically the
full-coincidence partition dominates: v2 R′(4^r) = v2((r−1)!) + v2 p_r, with p_s = Σ_{i<2m} C(2i,4)^s and
v2 p_s = v+2 (s = 1), v (s even), v+1 (s odd ≥ 3). Checked for v = 3..8, s ≤ 12. Not proved.

## Dead ends and counterexamples (whole project, for context)
* Decoupled GP3 margin bound: false (p = 259, j = 256, p′ = j′ = 3).
* GC1 under the weight cap alone: false. The double-spike family (A = 131074, primary e = 8A + 2 plus a secondary
  spike) gives −3, and it grows with A. That's why the odd proofs carry a 2-adic cap.
* Crude column bound τ over [1, K] (even m): false at m = 130 (label 8). Fixed with lo = min label.
* Even margin without a cap: false at m = 2^33 + 8 (labels {1, 32} in one column), and at m = 65540 (spike at i = 4,
  ten label-2 rows) unless the cap starts at i = 4.
* The even route for v2(m) ≤ 2 (n ≡ 8, 16 mod 32) is not an instantiation of the relaxed odd model (min −3).

## Data and scripts
dev/kraw/scans/: H2a_plan.md, bucket*.c/py, bucketdp.py, bucket_r40.py, h2a_air.py, h2a_air_out.txt.
The paper doc for the overall method: https://claude.ai/artifact/Bq6Ym7mQJx1cbMALNBkR17.
Mod-p certificates (Colab GPU) give per K_n ≠ 0 numerically for n ≤ 105, including n ≡ 4 mod 32 cases such as
36, 68 and 100.

## Site constraints
Lean 4 + Mathlib only, no `native_decide`, no `sorry`. A step proof is a single file that imports only its reduction,
with no string literals, `syntax` or `macro_rules`. The site's checker caps each check at **6 GB RAM (no swap) and
3400 s**, so keep files light.
