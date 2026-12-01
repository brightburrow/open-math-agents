import KrawDev.Gen

/-!
# WF. When the weight condition fails

For `n ≡ 4 (mod 8)`, `n % 32 ≠ 4`, the weight condition on `μ = n - 1`
(`v₂ C(μ, l) + 2 ≤ l + l % 2` for `1 ≤ l ≤ μ`) fails exactly when `n ≡ t (mod 2^(t+1))` for some
`t ≡ 4 (mod 8)`, `12 ≤ t < n` (matches the scan below `10^7`: `t = 12` or `20` there).
* **WF1** (`⇐`): fails at `l = t`, since `t · C(n-1, t) = (n - t) · C(n-1, t-1)`, `v₂ t = 2`,
  `v₂ (n - t) ≥ t + 1`.
* **WF2** (`⇒`): `v₂ C(μ, l) = ∑_{i<l} v₂ (μ - i) - v₂ (l!)`. Let `i*` maximise `A = v₂ (μ - i*)`;
  by G3 every other term is `≤ v₂ |i - i*|`, so the sum is `≤ A + v₂ (i*!) + v₂ ((l-1-i*)!)
  ≤ A + v₂ ((l-1)!)`, whence `v₂ C(μ, l) ≤ A - v₂ l`. Failure gives `A ≥ l - 1 + l % 2 + v₂ l`,
  and `t = i* + 1` works (parity of `n` rules out `A ≤ 2`, `n % 32 ≠ 4` rules out `t = 4`).
-/

namespace KrawDev

open Finset

/-- **WF1** (`⇐` of the characterisation). -/
theorem weight_fails_of_dvd (n t : ℕ) (ht8 : t % 8 = 4) (htn : t < n)
    (hd : 2 ^ (t + 1) ∣ n - t) :
    ¬ ∀ l : ℕ, 1 ≤ l → l ≤ n - 1 → padicValNat 2 ((n - 1).choose l) + 2 ≤ l + l % 2 := by
  intro hw
  have hwt := hw t (by omega) (by omega)
  have hk : t = (t - 1) + 1 := by omega
  have hid := Nat.choose_succ_right_eq (n - 1) (t - 1)
  rw [← hk, show n - 1 - (t - 1) = n - t by omega] at hid
  have hC : (n - 1).choose t ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hC' : (n - 1).choose (t - 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hN : n - t ≠ 0 := by omega
  have hv := congrArg (padicValNat 2) hid
  rw [padicValNat.mul hC (by omega), padicValNat.mul hC' hN] at hv
  have ht2 : padicValNat 2 t = 2 := by
    obtain ⟨k, hk⟩ : ∃ k, t = 2 ^ 2 * (2 * k + 1) := ⟨t / 8, by omega⟩
    rw [hk, padicValNat.mul (by norm_num) (by omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega)]
  have hNv : t + 1 ≤ padicValNat 2 (n - t) := (padicValNat_dvd_iff_le hN).1 hd
  omega

private lemma descF_ne_wf (n k : ℕ) (h : k ≤ n) : n.descFactorial k ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

private lemma v_fact_add_le_wf (r q : ℕ) :
    padicValNat 2 r.factorial + padicValNat 2 q.factorial ≤ padicValNat 2 (r + q).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := r + q) (k := r) (by omega)
  rw [show r + q - r = q by omega] at h
  have hv := congrArg (padicValNat 2) h
  have hc : (r + q).choose r ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [padicValNat.mul (mul_ne_zero hc (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.mul hc (Nat.factorial_ne_zero _)] at hv
  omega

private lemma sum_v_succ_wf (n : ℕ) :
    ∑ j ∈ range n, padicValNat 2 (j + 1) = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    ring

private lemma v_descF_sum_wf (m u : ℕ) (hu : u ≤ m) :
    padicValNat 2 (m.descFactorial u) = ∑ i ∈ range u, padicValNat 2 (m - i) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.descFactorial_succ, padicValNat.mul (by omega) (descF_ne_wf _ _ (by omega)),
      ih (by omega), sum_range_succ]
    ring

/-- **WF2** (`⇒` of the characterisation). -/
theorem dvd_of_weight_fails (n l : ℕ) (h8 : n % 8 = 4) (h32 : n % 32 ≠ 4) (hl1 : 1 ≤ l)
    (hln : l ≤ n - 1) (hf : l + l % 2 < padicValNat 2 ((n - 1).choose l) + 2) :
    ∃ t : ℕ, t % 8 = 4 ∧ 12 ≤ t ∧ t < n ∧ 2 ^ (t + 1) ∣ n - t := by
  -- `v₂ C(μ,l) + v₂ (l!) = ∑_{i<l} v₂ (μ - i)`
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (n - 1) l
  have hCne : (n - 1).choose l ≠ 0 := (Nat.choose_pos hln).ne'
  have hsum := v_descF_sum_wf (n - 1) l hln
  rw [hdesc, padicValNat.mul (Nat.factorial_ne_zero _) hCne] at hsum
  -- the dominant index
  have hne : (range l).Nonempty := ⟨0, mem_range.2 (by omega)⟩
  obtain ⟨is, his, hmax⟩ :=
    exists_max_image (range l) (fun i => padicValNat 2 (n - 1 - i)) hne
  rw [mem_range] at his
  have hsplit : padicValNat 2 (n - 1 - is) +
      ∑ i ∈ (range l).erase is, padicValNat 2 (n - 1 - i) =
      ∑ i ∈ range l, padicValNat 2 (n - 1 - i) :=
    add_sum_erase (range l) (fun i => padicValNat 2 (n - 1 - i)) (mem_range.2 his)
  set d : ℕ → ℕ := fun i => if i < is then padicValNat 2 (is - i) else padicValNat 2 (i - is)
    with hd
  have hrest : ∑ i ∈ (range l).erase is, padicValNat 2 (n - 1 - i) ≤ ∑ i ∈ range l, d i := by
    calc ∑ i ∈ (range l).erase is, padicValNat 2 (n - 1 - i) ≤ ∑ i ∈ (range l).erase is, d i := by
          apply sum_le_sum
          intro i hi
          rw [mem_erase, mem_range] at hi
          have hmi := hmax i (mem_range.2 hi.2)
          simp only [hd]
          split_ifs with hlt
          · have := min_padicValNat_sub_le (n - 1) i is hlt (by omega)
            rw [min_eq_left hmi] at this
            exact this
          · have := min_padicValNat_sub_le (n - 1) is i (by omega) (by omega)
            rw [min_eq_right hmi] at this
            exact this
      _ ≤ ∑ i ∈ range l, d i := sum_le_sum_of_subset (erase_subset _ _)
  have hdsum : ∑ i ∈ range l, d i =
      padicValNat 2 is.factorial + padicValNat 2 (l - 1 - is).factorial := by
    rw [← sum_range_add_sum_Ico _ (show is ≤ l by omega)]
    congr 1
    · rw [← sum_v_succ_wf is, ← sum_range_reflect (fun j => padicValNat 2 (j + 1)) is]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      simp only [hd, if_pos hj]
      congr 1
      omega
    · have hd1 : ∀ k, d (is + k) = padicValNat 2 k := by
        intro k
        simp only [hd, if_neg (show ¬ (is + k < is) by omega), Nat.add_sub_cancel_left]
      rw [sum_Ico_eq_sum_range, show l - is = (l - 1 - is) + 1 by omega, sum_range_succ']
      have hd0 : d is = 0 := by simpa using hd1 0
      simp only [hd1, hd0, add_zero]
      exact sum_v_succ_wf _
  -- `v₂ (l!) ≥ v₂ l + v₂ (is!) + v₂ ((l-1-is)!)`
  have hlf : padicValNat 2 l.factorial = padicValNat 2 l + padicValNat 2 (l - 1).factorial := by
    conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.factorial_succ]
    rw [padicValNat.mul (by omega) (Nat.factorial_ne_zero _), show l - 1 + 1 = l by omega]
  have hadd := v_fact_add_le_wf is (l - 1 - is)
  rw [show is + (l - 1 - is) = l - 1 by omega] at hadd
  -- small facts about `v₂ l`
  have hl2 : l % 2 = 0 → 1 ≤ padicValNat 2 l := fun h =>
    one_le_padicValNat_of_dvd (by omega) (by omega)
  have hl4 : l % 4 = 0 → 2 ≤ padicValNat 2 l := fun h =>
    (padicValNat_dvd_iff_le (by omega)).1 (by norm_num; omega)
  -- the witness `t = is + 1`, with `A = v₂ (n - t)`
  set A := padicValNat 2 (n - 1 - is) with hA
  have hnt : n - 1 - is = n - (is + 1) := by omega
  have hNne : n - (is + 1) ≠ 0 := by omega
  have hdv : ∀ k, k ≤ A → 2 ^ k ∣ n - (is + 1) := fun k hk => by
    rw [← hnt]; exact (pow_dvd_pow 2 hk).trans pow_padicValNat_dvd
  have d1 : 1 ≤ A → 2 ∣ n - (is + 1) := fun h => by simpa using hdv 1 h
  have d2 : 2 ≤ A → 4 ∣ n - (is + 1) := fun h => by simpa using hdv 2 h
  have d3 : 3 ≤ A → 8 ∣ n - (is + 1) := fun h => by simpa using hdv 3 h
  have d5 : 5 ≤ A → 32 ∣ n - (is + 1) := fun h => by simpa using hdv 5 h
  have key : (is + 1) % 8 = 4 ∧ 12 ≤ is + 1 ∧ is + 1 < n ∧ is + 1 + 1 ≤ A := by
    clear_value A d
    omega
  exact ⟨is + 1, key.1, key.2.1, key.2.2.1, hdv _ key.2.2.2⟩

end KrawDev
