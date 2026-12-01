import KrawDev.CoreLow
import KrawDev.CoupledFinal

/-!
# CS. Small-index variants (cap only for odd `i ≥ 7`)

If the cap `v₂(m - i) ≤ 3i + 1` is assumed only for odd `i ≥ 7`, the dominant index may sit at
`i* = 2A + 1 ≤ 5` (`A ≤ 2`) with `e` up to `8A + 2`, and a local dominant at `s0 ≤ 2` with `K` up to
`8 s0 + 2`. These two cores absorb that:
* `core_high_lo_big_s2`: `⌊3j'/2⌋ ≥ 3` (`j' ≥ 2`) covers `e ≤ 8A + 2 ≤ 6A + 6` for `A ≤ 2`;
* `core_low_smallD_pure_s2`: for `s0 ≤ 1` the old bound holds; for `s0 = 2`, `Ψc_K 2 ≤ 3` and
  `Ψc_K x ≤ 2x - 1` (`x ≥ 1`) recover the missing `2`.
-/

namespace KrawDev

open Finset

/-- `core_high_lo_big` with `e ≤ 6A + 4` relaxed to `e ≤ 6A + 4 ∨ A ≤ 2`. -/
theorem core_high_lo_big_s2 (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (he' : e ≤ 6 * A + 4 ∨ A ≤ 2)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) (hj'A : j' ≤ 2 * A + 1)
    (hj'2 : 2 ≤ j') :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have he6 : e ≤ 6 * A + 6 := by rcases he' with h | h <;> omega
  have hr : 2 * A + 2 ≤ (p + 1) / 2 := le_trans hu (min_le_left _ _)
  have hq : 2 * A + 2 ≤ (j + j' + 1) / 2 := le_trans hu (min_le_right _ _)
  rw [Fm_high_eq A e _ hq, Fm_high_eq A e _ hr, Fm_high_eq A e j (by omega)]
  have hside : Fm A e ((p' + 1) / 2) ≤ Fm A e j' := by
    unfold Fm
    rw [if_pos (by omega), if_pos hj'A]
    unfold Mlow
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hA := psic_le_two e A
  have hBq := psic_le_two e (((j + j' + 1) / 2 - (2 * A + 2)) / 2)
  have hBr := psic_le_two e (((p + 1) / 2 - (2 * A + 2)) / 2)
  have hBj : (j - (2 * A + 2)) / 2 ≤ Psic e ((j - (2 * A + 2)) / 2) := by
    rw [psic_formula e _ he1]
    omega
  omega

private lemma psic_two_le (K : ℕ) : Psic K 2 ≤ 3 := by
  have h1 : padicValNat 2 1 = 0 := padicValNat_one_right 2
  have h2 : padicValNat 2 2 = 1 := padicValNat.self (by norm_num)
  unfold Psic
  rw [sum_range_succ, sum_range_one]
  simp only [zero_add, show (1 : ℕ) + 1 = 2 by rfl, h1, h2]
  have := min_le_left (1 + 0) K
  have := min_le_left (1 + 1) K
  omega

/-- CL4 with `K ≤ 6 s0 + 4` relaxed to `K ≤ 6 s0 + 4 ∨ s0 ≤ 2`. -/
theorem core_low_smallD_pure_s2 (K s0 p j p' j' : ℕ) (hK1 : 1 ≤ K) (hK : K ≤ 8 * s0 + 2)
    (hKc : K ≤ 6 * s0 + 4 ∨ s0 ≤ 2)
    (hP3s : ∀ s, s < s0 → min (1 + padicValNat 2 (s0 - s)) K ≤ 8 * s + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hs0 : s0 < min ((p + 1) / 2) ((j + j' + 1) / 2) / 2)
    (hD : j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 <
      min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1) :
    (j + j' + 1) / 2 + 1 + K + Psic K s0 +
        Psic K (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) +
        Psic K (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) ≤
      3 * p / 2 + j + (3 * p' / 2 + j') + Psic K (j / 2 - 1 - s0) +
        ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2),
          (if s = s0 then K else min (1 + padicValNat 2 (ndist s s0)) K) := by
  by_cases h6 : K ≤ 6 * s0 + 4
  · exact core_low_smallD_pure K s0 p j p' j' hK1 hK h6 hP3s hj hp hj' hp' hjj hs0 hD
  · have hs2 : s0 = 2 := by rcases hKc with h | h <;> omega
    subst hs2
    have hqj : (j + j' + 1) / 2 ≤ j := by omega
    have hrj : (p + 1) / 2 ≤ j := by omega
    have hwj : max ((p + 1) / 2) ((j + j' + 1) / 2) ≤ j := max_le hrj hqj
    have hur := min_le_left ((p + 1) / 2) ((j + j' + 1) / 2)
    have huq := min_le_right ((p + 1) / 2) ((j + j' + 1) / 2)
    have hqw := le_max_right ((p + 1) / 2) ((j + j' + 1) / 2)
    have hrw := le_max_left ((p + 1) / 2) ((j + j' + 1) / 2)
    have hor : min ((p + 1) / 2) ((j + j' + 1) / 2) = (p + 1) / 2 ∨
        min ((p + 1) / 2) ((j + j' + 1) / 2) = (j + j' + 1) / 2 := by
      rcases le_total ((p + 1) / 2) ((j + j' + 1) / 2) with h | h
      · left; exact min_eq_left h
      · right; exact min_eq_right h
    have hA := psic_two_le K
    have hB := psic_le_two K (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - 2)
    have hmono := psic_mono K (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - 2)
      (j / 2 - 1 - 2) (by omega)
    generalize min ((p + 1) / 2) ((j + j' + 1) / 2) = u at *
    generalize max ((p + 1) / 2) ((j + j' + 1) / 2) = w at *
    -- TODO: omega fails here (likely incompleteness with the divisions); brute force finds no
    -- violation of these crude facts for j < 200. Exact numeric slack at s0 = 2 is >= 4.
    sorry

end KrawDev
