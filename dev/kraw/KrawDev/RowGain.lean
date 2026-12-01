import KrawDev.Defs
import KrawDev.Valuations

/-!
# Row gain: a refined divisibility of `Rn` for even rows
-/

namespace KrawDev

/-- Row gain: for even `i` and `1 ≤ k ≤ i ≤ n - 1`, `Rn n i k` is divisible by
`2 ^ (v₂ C(n-1,i) + k + k%2 - v₂ C(n-1,k))`. -/
theorem Rn_gain (n i k : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) (hin : i ≤ n - 1) (hi : i % 2 = 0) :
    (2 : ℤ) ^ (padicValNat 2 ((n - 1).choose i) + k + k % 2 - padicValNat 2 ((n - 1).choose k)) ∣
      Rn n i k := by
  unfold Rn
  rw [if_pos hki]
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = n - 1 := ⟨_, rfl⟩
  rw [← hμdef] at hin ⊢
  have hkμ : k ≤ μ := le_trans hki hin
  obtain ⟨r, hr⟩ : ∃ r, i = 2 * r := ⟨i / 2, by omega⟩
  have hcm := Nat.choose_mul (n := μ) (k := i) (s := k) hki
  have hA : μ.choose i ≠ 0 := (Nat.choose_pos hin).ne'
  have hB : i.choose k ≠ 0 := (Nat.choose_pos hki).ne'
  have hC : μ.choose k ≠ 0 := (Nat.choose_pos hkμ).ne'
  have hD : (μ - k).choose (i - k) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hv := congrArg (padicValNat 2) hcm
  rw [padicValNat.mul hA hB, padicValNat.mul hC hD] at hv
  have hodd : k % 2 ≤ padicValNat 2 (i.choose k) := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · omega
    · rw [h]
      refine one_le_padicValNat_of_dvd hB ?_
      rw [hr]; exact two_dvd_choose_even_odd r k h
  have hle : padicValNat 2 (μ.choose i) + k + k % 2 - padicValNat 2 (μ.choose k) ≤
      k + padicValNat 2 ((μ - k).choose (i - k)) := by
    omega
  have hnat : 2 ^ (padicValNat 2 (μ.choose i) + k + k % 2 - padicValNat 2 (μ.choose k)) ∣
      2 ^ k * (μ - k).choose (i - k) := by
    refine dvd_trans (pow_dvd_pow 2 hle) ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ pow_padicValNat_dvd
  have hint : (2 : ℤ) ^ (padicValNat 2 (μ.choose i) + k + k % 2 - padicValNat 2 (μ.choose k)) ∣
      (2 : ℤ) ^ k * (((μ - k).choose (i - k) : ℕ) : ℤ) := by
    exact_mod_cast Int.natCast_dvd_natCast.mpr hnat
  have hneg : (-2 : ℤ) ^ k = (-1) ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [hneg, mul_assoc]
  exact dvd_mul_of_dvd_right hint _

private lemma ds2 (x : ℕ) : (Nat.digits 2 x).sum = x % 2 + (Nat.digits 2 (x / 2)).sum := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [Nat.digits_def' (by norm_num) hx]; simp

private lemma ds4 (x : ℕ) :
    (Nat.digits 2 x).sum = x % 2 + (x / 2) % 2 + (Nat.digits 2 (x / 4)).sum := by
  rw [ds2 x, ds2 (x / 2)]
  have : x / 2 / 2 = x / 4 := by omega
  rw [this]; ring

private lemma kummer2 (N k : ℕ) (hk : k ≤ N) :
    padicValNat 2 (N.choose k) =
      (Nat.digits 2 k).sum + (Nat.digits 2 (N - k)).sum - (Nat.digits 2 N).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (k := k) (n := N - k)
  rw [Nat.sub_add_cancel hk] at h
  simpa using h

theorem v2_choose_four_mul_sub_one (m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ 4 * m - 1) :
    padicValNat 2 ((4 * m - 1).choose k) = padicValNat 2 ((m - 1).choose (k / 4)) := by
  have hq : k / 4 ≤ m - 1 := by omega
  rw [kummer2 _ _ hk, kummer2 _ _ hq]
  have e1 := ds4 k
  have e2 := ds4 (4 * m - 1 - k)
  have e3 := ds4 (4 * m - 1)
  have f1 : (4 * m - 1 - k) / 4 = m - 1 - k / 4 := by omega
  have f2 : (4 * m - 1) / 4 = m - 1 := by omega
  rw [f1] at e2
  rw [f2] at e3
  omega

end KrawDev
