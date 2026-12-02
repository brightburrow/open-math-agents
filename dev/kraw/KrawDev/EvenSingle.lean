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

theorem tauCL_self (M k : ℕ) : tauCL M k k = padicValNat 2 (M.choose (k + 1)) := by
  unfold tauCL
  rw [dif_pos le_rfl]
  simp

/-- Helper: sums over a label function with a single nonzero entry. -/
private theorem sum_eq_of_supp_singleton {m : ℕ} (h : Fin (2 * m) → ℕ) (i0 : Fin (2 * m))
    (hs : supp h = {i0}) : ∑ i, h i = h i0 := by
  rw [← Finset.sum_filter_ne_zero]
  have : (Finset.univ.filter fun i => h i ≠ 0) = supp h := rfl
  rw [this, hs, Finset.sum_singleton]

private theorem sum_eq_zero_of_supp_empty {m : ℕ} (h : Fin (2 * m) → ℕ) (hs : supp h = ∅) :
    ∑ i, h i = 0 := by
  rw [← Finset.sum_filter_ne_zero]
  have : (Finset.univ.filter fun i => h i ≠ 0) = supp h := rfl
  rw [this, hs, Finset.sum_empty]

/-- The core inequality for a single labelled row, from `single_row_gain` (the `h`-side case). -/
private theorem core_single_h (m : ℕ) (hm1 : 1 ≤ m)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (h g : Fin (2 * m) → ℕ) (hs : (supp h).card = 1) (hg : supp g = ∅)
    (j j' : ℕ) (hj : j ≤ (supp h).card) (hp : (supp h).card ≤ 2 * j)
    (hj' : j' ≤ (supp g).card) (lo : ℕ) (hloh : ∀ i, h i ≠ 0 → lo ≤ h i)
    (hatt : ∃ i, h i ≠ 0 ∧ lo = h i) :
    (j + j' + 1) / 2 + padicValNat 2 (m.descFactorial ((j + j' + 1) / 2)) + 1 +
        padicValNat 2 (m.descFactorial (((supp h).card + 1) / 2)) +
        padicValNat 2 (m.descFactorial (((supp g).card + 1) / 2)) +
        2 * ((supp h).card + (supp g).card) ≤
      3 * (supp h).card / 2 + 3 * (supp g).card / 2 + j + padicValNat 2 (m.descFactorial j) +
        j' + padicValNat 2 (m.descFactorial j') +
        ((∑ i ∈ supp h, gK m (h i)) + ∑ i ∈ supp g, gK m (g i)) +
        tauCL (2 * m) lo (∑ i, h i + ∑ i, g i) := by
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.1 hs
  have hmem : i0 ∈ supp h := by rw [hi0]; simp
  have hk : h i0 ≠ 0 := by
    have := hmem; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hlo : lo = h i0 := by
    obtain ⟨i, hi, hlo⟩ := hatt
    have : i ∈ supp h := by simp [supp, hi]
    rw [hi0, Finset.mem_singleton] at this
    rw [hlo, this]
  have hcg : (supp g).card = 0 := by rw [hg]; simp
  have hj1 : j = 1 := by omega
  have hj0 : j' = 0 := by omega
  have hsumh := sum_eq_of_supp_singleton h i0 hi0
  have hsumg := sum_eq_zero_of_supp_empty g hg
  have hG : ∑ i ∈ supp h, gK m (h i) = gK m (h i0) := by rw [hi0, Finset.sum_singleton]
  have hG0 : ∑ i ∈ supp g, gK m (g i) = 0 := by rw [hg, Finset.sum_empty]
  have hrow := single_row_gain m (h i0) hm1 (Nat.one_le_iff_ne_zero.2 hk)
    (fun hk' => by have := hw2 (h i0) (Nat.one_le_iff_ne_zero.2 hk) hk'; omega)
  rw [hsumh, hsumg, hG, hG0, hlo]
  simp only [add_zero]
  rw [tauCL_self, hs, hcg, hj1, hj0]
  simp only [Nat.descFactorial_one, Nat.descFactorial_zero, padicValNat.one]
  norm_num
  omega

/-- The core inequality for a single labelled row, from `single_row_gain` (the `g`-side case). -/
private theorem core_single_g (m : ℕ) (hm1 : 1 ≤ m)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (h g : Fin (2 * m) → ℕ) (hs : (supp g).card = 1) (hg : supp h = ∅)
    (j j' : ℕ) (hj : j ≤ (supp h).card)
    (hj' : j' ≤ (supp g).card) (hp' : (supp g).card ≤ 2 * j') (lo : ℕ) (hlog : ∀ i, g i ≠ 0 → lo ≤ g i)
    (hatt : ∃ i, g i ≠ 0 ∧ lo = g i) :
    (j + j' + 1) / 2 + padicValNat 2 (m.descFactorial ((j + j' + 1) / 2)) + 1 +
        padicValNat 2 (m.descFactorial (((supp h).card + 1) / 2)) +
        padicValNat 2 (m.descFactorial (((supp g).card + 1) / 2)) +
        2 * ((supp h).card + (supp g).card) ≤
      3 * (supp h).card / 2 + 3 * (supp g).card / 2 + j + padicValNat 2 (m.descFactorial j) +
        j' + padicValNat 2 (m.descFactorial j') +
        ((∑ i ∈ supp h, gK m (h i)) + ∑ i ∈ supp g, gK m (g i)) +
        tauCL (2 * m) lo (∑ i, h i + ∑ i, g i) := by
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.1 hs
  have hmem : i0 ∈ supp g := by rw [hi0]; simp
  have hk : g i0 ≠ 0 := by
    have := hmem; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hlo : lo = g i0 := by
    obtain ⟨i, hi, hlo⟩ := hatt
    have : i ∈ supp g := by simp [supp, hi]
    rw [hi0, Finset.mem_singleton] at this
    rw [hlo, this]
  have hch : (supp h).card = 0 := by rw [hg]; simp
  have hj0 : j = 0 := by omega
  have hj1 : j' = 1 := by omega
  have hsumg := sum_eq_of_supp_singleton g i0 hi0
  have hsumh := sum_eq_zero_of_supp_empty h hg
  have hG : ∑ i ∈ supp g, gK m (g i) = gK m (g i0) := by rw [hi0, Finset.sum_singleton]
  have hG0 : ∑ i ∈ supp h, gK m (h i) = 0 := by rw [hg, Finset.sum_empty]
  have hrow := single_row_gain m (g i0) hm1 (Nat.one_le_iff_ne_zero.2 hk)
    (fun hk' => by have := hw2 (g i0) (Nat.one_le_iff_ne_zero.2 hk) hk'; omega)
  rw [hsumh, hsumg, hG, hG0, hlo]
  simp only [add_zero, zero_add]
  rw [tauCL_self, hs, hch, hj1, hj0]
  simp only [Nat.descFactorial_one, Nat.descFactorial_zero, padicValNat.one]
  norm_num
  omega

/-- The single-labelled-row case of `margin_even_core_lo`. -/
theorem margin_even_core_lo_single (m : ℕ) (hm1 : 1 ≤ m)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (h g : Fin (2 * m) → ℕ) (hn : (supp h).card + (supp g).card = 1)
    (lo : ℕ) (hloh : ∀ i, h i ≠ 0 → lo ≤ h i) (hlog : ∀ i, g i ≠ 0 → lo ≤ g i)
    (hatt : (∃ i, h i ≠ 0 ∧ lo = h i) ∨ (∃ i, g i ≠ 0 ∧ lo = g i))
    (j j' : ℕ) (hj : j ≤ (supp h).card) (hp : (supp h).card ≤ 2 * j)
    (hj' : j' ≤ (supp g).card) (hp' : (supp g).card ≤ 2 * j') :
    (j + j' + 1) / 2 + padicValNat 2 (m.descFactorial ((j + j' + 1) / 2)) + 1 +
        padicValNat 2 (m.descFactorial (((supp h).card + 1) / 2)) +
        padicValNat 2 (m.descFactorial (((supp g).card + 1) / 2)) +
        2 * ((supp h).card + (supp g).card) ≤
      3 * (supp h).card / 2 + 3 * (supp g).card / 2 + j + padicValNat 2 (m.descFactorial j) +
        j' + padicValNat 2 (m.descFactorial j') +
        ((∑ i ∈ supp h, gK m (h i)) + ∑ i ∈ supp g, gK m (g i)) +
        tauCL (2 * m) lo (∑ i, h i + ∑ i, g i) := by
  rcases (by omega : ((supp h).card = 1 ∧ (supp g).card = 0) ∨
      ((supp h).card = 0 ∧ (supp g).card = 1)) with ⟨h1, h0⟩ | ⟨h0, h1⟩
  · have hg : supp g = ∅ := Finset.card_eq_zero.1 h0
    refine core_single_h m hm1 hw2 h g h1 hg j j' hj hp hj' lo hloh ?_
    rcases hatt with hh | hh
    · exact hh
    · obtain ⟨i, hi, _⟩ := hh
      exact absurd (by simp [supp, hi] : i ∈ supp g) (by rw [hg]; simp)
  · have hh : supp h = ∅ := Finset.card_eq_zero.1 h0
    refine core_single_g m hm1 hw2 h g h1 hh j j' hj hj' hp' lo hlog ?_
    rcases hatt with hh' | hh'
    · obtain ⟨i, hi, _⟩ := hh'
      exact absurd (by simp [supp, hi] : i ∈ supp h) (by rw [hh]; simp)
    · exact hh'

end KrawDev
