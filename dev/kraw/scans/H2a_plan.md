# H2a plan: n ≡ 4 (mod 32), v := v₂(m−1) ∈ {3, 4}  (n = 4m, so v₂(n−4) ∈ {5, 6})

## Where the current route fails
* Row side (`Rn_dvd_gen`): only label **4** is deficient. Min row gain `g(4) = 4 − v` (1 at v=3, 0 at v=4);
  every other label k ≤ 12 has `g(k) ≥ 2`. So the weight condition fails only at l = 4, i.e. P3 at i = 1.
* Column side (`col_bound_gen`/GM1): the column margin `E_col` stays ≥ 1 for every (p, p′) with ≤ 12 rows
  (true F, m = 9…165905). The only loss is the row-side deficit `n₄·(2 − g(4))` for terms with `n₄` rows labelled 4.
* Hence the failing term classes are exactly the multisets containing ≥ 1 label 4 (all others satisfy the old proof).

## Exact bucket margins (dev/kraw/scans/h2a_air.py, bucketdp.py)
Every route-failing multiset (rows ≤ 6, labels ≤ 12 at m = 9, 17; smaller bounds at larger m), exact margin =
row-position sums (R′ = Σ_inj ∏ C(2i,k)) + exact column DP:
| v | m tested | failing multisets | min exact bucket E |
|---|----------|-------------------|--------------------|
| 3 | 9, 25, 41, 9225 | 2–80 | 8 |
| 4 | 17, 49, 81, 337 | 163–19464 | 5 |
Single label-4 row: `E = g(4) − 1 + v₂ C(2m,5) = 3` for every v. Label-4^r alone, r ≤ 40: min E = 7 (v=3), 6 (v=4).
At v ≥ 5 the route fails (dips below 1: r=8 at v=5, r=4 at v=6), hence H2b.

## Statements to replace
1. `Rn_dvd_gen` (row bucket) — keep for labels ≠ 4; for label 4 only the *symmetric-function bucket* survives:
   `v₂ Σ_inj ∏ Rn(2i_r, 4)/C(μ,2i_r) ≥ r·(4 − v₂ C(μ,4)) + v₂((r−1)!) + v₂ p_r`, p_s = Σ_i C(2i,4)^s,
   with the conjectured closed form v₂ p_s = v+2 (s=1), v (s even), v+1 (s odd ≥ 3).
2. `col_bound_gen` — replace the termwise `Finset.dvd_sum` over placements ψ by a bucket over the *label multiset*:
   `Σ_{h ~ M, g ~ M′} (…) = Σ_{ψ,φ} wt wt′ C(2m−|I|−|J|, m−|I|)`, using the hockey-stick/column-sum lemma
   `Σ_{c<2m} C(c,k) = C(2m,k+1)` (single row) and its r-row generalisation; conjecture: column v₂ gains ≈ +1 per row
   (independent of v), enough to cover the row loss (4 − v) + 1 per row for v ≤ 4.
3. Assembly `permanent_ne_zero_gen`: regroup `Σ_h A_h N(h,·)` by label multiset (N depends on h only through its multiset),
   leading term unchanged (`h = g = 0`).

## Open problems (need Opus)
* Proof of the r-row bounds in (1)–(2) for all r (numerics only to r = 40, v ≤ 4).
* v₂ p_s closed form (Faulhaber-type sum of C(2i,4)^s over i < 2m).
* Mixed multisets with several deficient labels: only label 4 is deficient at v ≤ 4, so mixed means {4^a} plus non-deficient labels; checked {4^a,1^b} ≤ 4+4: fine.
