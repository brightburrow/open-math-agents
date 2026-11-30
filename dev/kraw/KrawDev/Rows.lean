import KrawDev.Valuations

/-!
# R. Row factors

`Rn (4m) (2i) k = (-2)^k C(μ - k, 2i - k)` and `C(μ, k) C(μ - k, 2i - k) = C(μ, 2i) C(2i, k)`
(`Nat.choose_mul`). So `v2 Rn = k + v2 C(μ,2i) + v2 C(2i,k) - v2 C(μ,k)`
`≥ v2 C(μ,2i) + (k - v2 C(μ,k)) + (k % 2) ≥ v2 C(μ,2i) + 2` by **V1a**, **V1b**.
-/

namespace KrawDev

open Finset

/-- **R0** -/
theorem Rn_zero (n i : ℕ) : Rn n i 0 = (((n - 1).choose i : ℕ) : ℤ) := by
  simp [Rn]

/-- **R1** One labelled row gains two powers of 2 over the baseline `C(μ, 2i)`. -/
theorem Rn_dvd (b : ℕ) (hb : 1 ≤ b) (i k : ℕ) (hi : i < 2 * (2 ^ b - 1)) (hk : 1 ≤ k) :
    (2 : ℤ) ^ (padicValNat 2 ((4 * (2 ^ b - 1) - 1).choose (2 * i)) + 2) ∣
      Rn (4 * (2 ^ b - 1)) (2 * i) k := by
  unfold Rn
  split_ifs with hki
  swap
  · exact dvd_zero _
  have hP : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have hμ : 4 * (2 ^ b - 1) - 1 = 2 ^ (b + 2) - 5 := by
    rw [pow_add]; omega
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = 4 * (2 ^ b - 1) - 1 := ⟨_, rfl⟩
  rw [← hμdef]
  rw [← hμdef] at hμ
  have h2i : 2 * i ≤ μ := by omega
  have hkμ : k ≤ μ := le_trans hki h2i
  -- valuations
  have hcm := Nat.choose_mul (n := μ) (k := 2 * i) (s := k) hki
  have hA : μ.choose (2 * i) ≠ 0 := (Nat.choose_pos h2i).ne'
  have hB : (2 * i).choose k ≠ 0 := (Nat.choose_pos hki).ne'
  have hC : μ.choose k ≠ 0 := (Nat.choose_pos hkμ).ne'
  have hD : (μ - k).choose (2 * i - k) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hv := congrArg (padicValNat 2) hcm
  rw [padicValNat.mul hA hB, padicValNat.mul hC hD] at hv
  have hw := weight_bound b hb k hk (by omega)
  rw [← hμ] at hw
  have hodd : k % 2 ≤ padicValNat 2 ((2 * i).choose k) := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · omega
    · rw [h]; exact one_le_padicValNat_of_dvd hB (two_dvd_choose_even_odd i k h)
  have hle : padicValNat 2 (μ.choose (2 * i)) + 2 ≤ k + padicValNat 2 ((μ - k).choose (2 * i - k)) := by
    omega
  have hnat : 2 ^ (padicValNat 2 (μ.choose (2 * i)) + 2) ∣ 2 ^ k * (μ - k).choose (2 * i - k) := by
    refine dvd_trans (pow_dvd_pow 2 hle) ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ pow_padicValNat_dvd
  have hint : (2 : ℤ) ^ (padicValNat 2 (μ.choose (2 * i)) + 2) ∣
      (2 : ℤ) ^ k * (((μ - k).choose (2 * i - k) : ℕ) : ℤ) := by
    exact_mod_cast Int.natCast_dvd_natCast.mpr hnat
  have hneg : (-2 : ℤ) ^ k = (-1) ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [hneg, mul_assoc]
  exact dvd_mul_of_dvd_right hint _

/-- **R2** Product over the rows (from R0, R1 and `Finset.prod` divisibility). -/
theorem prod_Rn_dvd (b : ℕ) (hb : 1 ≤ b) (h : Fin (2 * (2 ^ b - 1)) → ℕ) :
    (2 : ℤ) ^ ((∑ i : Fin (2 * (2 ^ b - 1)),
        padicValNat 2 ((4 * (2 ^ b - 1) - 1).choose (2 * i.val))) + 2 * (supp h).card) ∣
      ∏ i : Fin (2 * (2 ^ b - 1)), Rn (4 * (2 ^ b - 1)) (2 * i.val) (h i) := by
  have hcard : (supp h).card = ∑ i : Fin (2 * (2 ^ b - 1)), if h i ≠ 0 then 1 else 0 := by
    simp [supp, Finset.card_filter]
  have hexp : (∑ i : Fin (2 * (2 ^ b - 1)),
        padicValNat 2 ((4 * (2 ^ b - 1) - 1).choose (2 * i.val))) + 2 * (supp h).card =
      ∑ i : Fin (2 * (2 ^ b - 1)), (padicValNat 2 ((4 * (2 ^ b - 1) - 1).choose (2 * i.val)) +
        2 * (if h i ≠ 0 then 1 else 0)) := by
    rw [hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hexp, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  by_cases hi : h i = 0
  · simp only [hi, ne_eq, not_true_eq_false, if_false, mul_zero, add_zero, Rn_zero]
    exact_mod_cast Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
  · simp only [hi, ne_eq, not_false_eq_true, if_true, mul_one]
    exact Rn_dvd b hb i.val (h i) i.isLt (Nat.one_le_iff_ne_zero.mpr hi)

end KrawDev
