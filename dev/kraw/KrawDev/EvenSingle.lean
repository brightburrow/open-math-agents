import KrawDev.EvenFamily
import KrawDev.RowGain

/-!
# ES. The single-row case (C2) of the even margin

For every `m ≥ 1` and label `k ≥ 1` with the (weak) row weight bound `v₂ C(4m-1, k) ≤ k + k % 2`:
`v₂ m + 2 ≤ gK m k + v₂ C(2m, k+1)`, i.e. one row pays its own `τ`-loss `a = v₂ m` (`C2`).
Paper: `C(N,y)C(y,x) = C(N,x)C(N-x,y-x)` with `N = m-1`, `y = ⌊k/2⌋`, `x = ⌊k/4⌋`.
-/

namespace KrawDev

private lemma ds2' (x : ℕ) : (Nat.digits 2 x).sum = x % 2 + (Nat.digits 2 (x / 2)).sum := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [Nat.digits_def' (by norm_num) hx]; simp

private lemma kummer2' (N k : ℕ) (hk : k ≤ N) :
    padicValNat 2 (N.choose k) =
      (Nat.digits 2 k).sum + (Nat.digits 2 (N - k)).sum - (Nat.digits 2 N).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (k := k) (n := N - k)
  rw [Nat.sub_add_cancel hk] at h
  simpa using h

/-- `v₂ C(2m-1, k) = v₂ C(m-1, ⌊k/2⌋)` for `k ≤ 2m - 1`. -/
theorem v2_choose_two_mul_sub_one (m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ 2 * m - 1) :
    padicValNat 2 ((2 * m - 1).choose k) = padicValNat 2 ((m - 1).choose (k / 2)) := by
  have hq : k / 2 ≤ m - 1 := by omega
  rw [kummer2' _ _ hk, kummer2' _ _ hq]
  have e1 := ds2' k
  have e2 := ds2' (2 * m - 1 - k)
  have e3 := ds2' (2 * m - 1)
  have f1 : (2 * m - 1 - k) / 2 = m - 1 - k / 2 := by omega
  have f2 : (2 * m - 1) / 2 = m - 1 := by omega
  rw [f1] at e2
  rw [f2] at e3
  have g1 : (2 * m - 1) % 2 = 1 := by omega
  have g2 : (2 * m - 1 - k) % 2 + k % 2 = 1 := by omega
  omega

/-- `v₂ C(n, j) ≤ n`. -/
theorem v2_choose_le (n j : ℕ) : padicValNat 2 (n.choose j) ≤ n := by
  have hpos : n.choose j ≠ 0 ∨ n < j := by
    by_cases h : j ≤ n
    · left; exact (Nat.choose_pos h).ne'
    · right; omega
  rcases hpos with h | h
  · have hd : 2 ^ padicValNat 2 (n.choose j) ∣ n.choose j := pow_padicValNat_dvd
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
    have h2 := Nat.choose_le_two_pow n j
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (this.trans h2)
  · rw [Nat.choose_eq_zero_of_lt h]; simp

theorem two_mul_le_two_pow (v : ℕ) (hv : 1 ≤ v) : 2 * v ≤ 2 ^ v := by
  induction v, hv using Nat.le_induction with
  | base => norm_num
  | succ v hv ih => rw [pow_succ]; omega

/-- **C2** The single-row bound. -/
theorem single_row_gain (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hwt : k ≤ 4 * m - 1 → padicValNat 2 ((4 * m - 1).choose k) ≤ k + k % 2) :
    padicValNat 2 m + 2 ≤ gK m k + padicValNat 2 ((2 * m).choose (k + 1)) := by
  by_cases hk2 : k ≤ 2 * m - 1
  · have hk4 : k ≤ 4 * m - 1 := by omega
    have hw := hwt hk4
    have hx := v2_choose_four_mul_sub_one m k hm hk4
    have hy := v2_choose_two_mul_sub_one m k hm hk2
    -- C(2m, k+1) (k+1) = 2m C(2m-1, k)
    have hid := Nat.add_one_mul_choose_eq (2 * m - 1) k
    rw [show 2 * m - 1 + 1 = 2 * m by omega] at hid
    have hC1 : (2 * m - 1).choose k ≠ 0 := (Nat.choose_pos hk2).ne'
    have hC2 : (2 * m).choose (k + 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hv := congrArg (padicValNat 2) hid
    rw [padicValNat.mul (by omega) hC1, padicValNat.mul hC2 (by omega)] at hv
    have h2m : padicValNat 2 (2 * m) = padicValNat 2 m + 1 := by
      rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]; ring
    -- Pascal-type identity relating C(N,y), C(y,x), C(N,x)
    have hxy : k / 4 ≤ k / 2 := by omega
    have hyN : k / 2 ≤ m - 1 := by omega
    have hcm := Nat.choose_mul (n := m - 1) (k := k / 2) (s := k / 4) hxy
    have hA : (m - 1).choose (k / 2) ≠ 0 := (Nat.choose_pos hyN).ne'
    have hB : (k / 2).choose (k / 4) ≠ 0 := (Nat.choose_pos hxy).ne'
    have hC : (m - 1).choose (k / 4) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hD : (m - 1 - k / 4).choose (k / 2 - k / 4) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hvv := congrArg (padicValNat 2) hcm
    rw [padicValNat.mul hA hB, padicValNat.mul hC hD] at hvv
    have hyb := v2_choose_le (k / 2) (k / 4)
    -- `v₂ (k+1)` bounds
    have hkk : padicValNat 2 (k + 1) ≤ (k + 1) / 2 ∨ k % 2 = 0 := by
      by_cases hodd : k % 2 = 0
      · right; exact hodd
      · left
        by_cases hv0 : padicValNat 2 (k + 1) = 0
        · omega
        · have h1 : 2 ^ padicValNat 2 (k + 1) ≤ k + 1 :=
            Nat.le_of_dvd (by omega) pow_padicValNat_dvd
          have h2 := two_mul_le_two_pow _ (Nat.one_le_iff_ne_zero.2 hv0)
          omega
    have hk0 : k % 2 = 0 → padicValNat 2 (k + 1) = 0 := fun h =>
      padicValNat.eq_zero_of_not_dvd (by omega)
    unfold gK
    omega
  · -- `k ≥ 2m`: the central binomial vanishes, `gK` is large
    push_neg at hk2
    rw [Nat.choose_eq_zero_of_lt (by omega : 2 * m < k + 1), padicValNat.zero, add_zero]
    unfold gK
    have ha : padicValNat 2 m + 1 ≤ m := by
      have h1 : 2 ^ padicValNat 2 m ≤ m := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have := Nat.lt_two_pow_self (n := padicValNat 2 m)
      omega
    by_cases hk4 : k ≤ 4 * m - 1
    · have hx := v2_choose_four_mul_sub_one m k hm hk4
      have hb := v2_choose_le (m - 1) (k / 4)
      omega
    · rw [Nat.choose_eq_zero_of_lt (by omega : 4 * m - 1 < k), padicValNat.zero]
      omega

end KrawDev
