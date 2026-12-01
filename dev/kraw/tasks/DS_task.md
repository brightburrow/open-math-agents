# Sonnet task: Lean lemma DS (distinct column sums), file dev/kraw/KrawDev/DistinctSum.lean
Imports: Mathlib only (plus KrawDev.Defs if handy). No sorry, no native_decide. Check: dev/kraw/check.sh DistinctSum.

Definitions to introduce:
- `IV K f : Prop := ∃ α : ℕ → ℤ, ∀ c, f c = ∑ t ∈ Finset.Icc 1 K, α t * (c.choose t : ℤ)` (f : ℕ → ℤ).
- `tauC (M K : ℕ) : ℕ := min over t ∈ [1, K] of padicValNat 2 (M.choose (t+1))` (M = 2m; define with
  Finset.inf' or as a ℕ with lemma `tauC_le : ∀ t, 1 ≤ t → t ≤ K → tauC M K ≤ padicValNat 2 (M.choose (t+1))`
  and `tauC_mono : K ≤ K' → tauC M K' ≤ tauC M K`). Require 1 ≤ K, (K + 1 ≤ M) where needed.
Lemmas:
1. `IV_mul : IV K f → IV L g → IV (K + L) (f * g)` using C(c,k)C(c,l) = Σ_{s} C(s,k) C(k, s−l) C(c,s)
   (Mathlib: `Nat.choose_mul` / Vandermonde; any valid ℕ-coefficient expansion with s ∈ [max k l, k+l] works;
   only s ≥ 1 and s ≤ k + l matter).
2. `sum_choose_range : ∑ c ∈ range M, (c.choose t : ℤ) = M.choose (t+1)` (Mathlib `Nat.sum_range_choose`).
3. `IV_sum_dvd : IV K f → 2^(tauC M K) ∣ ∑ c ∈ range M, f c` (need t ≤ K ≤ M−1 or handle C = 0 cases).
4. **DS**: for t ≥ 1, f : Fin t → ℕ → ℤ with IV (Ks b) (f b), ∑ Ks ≤ K:
   `2^(tauC M K) ∣ ∑ c : Fin t ↪ Fin M, ∏ b, f b (c b)`. Induction on t; peel the last coordinate; for the excluded
   values subtract Σ_{b<t} f_t(c_b) and merge into f_b (IV_mul), using tauC_mono. Any equivalent formulation of the
   injective sum (e.g. over `Finset.univ.filter Function.Injective` on `Fin t → Fin M`) is fine; state it clearly in the
   file's doc comment.
Report: the final statements (copy them into the doc comment) and whether everything compiles.
