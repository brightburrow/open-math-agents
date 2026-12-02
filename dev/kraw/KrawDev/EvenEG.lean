import KrawDev.OddRelaxedFinal
import KrawDev.GenMargin

/-!
# EEG. `EG_bound` for `a = v₂ m ≥ 3` from the relaxed odd GC1 (`M = m - 1` shift)

`F_m (k+1) = a + F_M k` with `M = m - 1` odd. The column-count inequality for even `m` is then the odd
inequality for `M` at shifted arguments `(P, J) = (max (p-2) (j-1), j-1)`; the constant `a`
cancels. The relaxed cap `3 i' + 4` comes from `hcapE` (`v₂ (m-i) ≤ 3 i + 1` at `i = i' + 1`).
-/

namespace KrawDev

open Finset

/-- Window model for odd `M` under `P3` and the relaxed cap `3 i + 4`. -/
theorem window_model_rlx (M : ℕ) (hM : M % 2 = 1)
    (hP3 : ∀ i, 1 ≤ i → i < M → padicValNat 2 (M - i) ≤ 4 * i - 2)
    (hcap : ∀ i, 7 ≤ i → i % 2 = 1 → i < M → padicValNat 2 (M - i) ≤ 3 * i + 4)
    (K : ℕ) (hK : K ≤ M) :
    ∃ A e, 1 ≤ e ∧ e ≤ 8 * A + 2 ∧ e ≤ 6 * A + 7 ∧
      (∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2) ∧
      (∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7) ∧
      ∀ k ≤ K, padicValNat 2 (M.descFactorial k) = Fs A e k := by
  suffices hseq : ∃ A e, 1 ≤ e ∧ e ≤ 8 * A + 2 ∧ e ≤ 6 * A + 7 ∧
      (∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2) ∧
      (∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7) ∧
      ∀ i < K, padicValNat 2 (M - i) = aseq A e i by
    obtain ⟨A, e, h1, h2, h3, h4, h5, h6⟩ := hseq
    refine ⟨A, e, h1, h2, h3, h4, h5, fun k hk => ?_⟩
    rw [descFactorial_padicVal_sum M k (by omega), Fs]
    exact Finset.sum_congr rfl fun i hi => h6 i (by simp at hi; omega)
  by_cases hK2 : K ≤ 1
  · refine ⟨0, 1, le_refl _, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · intro s hs; omega
    · intro s _ hs; omega
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have h0 : padicValNat 2 M = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
      simp [aseq, h0]
  · have hne : ((Finset.range K).filter (fun i => i % 2 = 1)).Nonempty :=
      ⟨1, by simp; omega⟩
    obtain ⟨is, his, hmax⟩ := Finset.exists_max_image _ (fun i => padicValNat 2 (M - i)) hne
    simp only [Finset.mem_filter, Finset.mem_range] at his
    obtain ⟨A, hA⟩ : ∃ A, is = 2 * A + 1 := ⟨is / 2, by omega⟩
    set e := padicValNat 2 (M - is) with he
    have hm2 : 2 ≤ M := by omega
    have he1 : 1 ≤ e := by
      have h1 := hmax 1 (by simp; omega)
      have : 1 ≤ padicValNat 2 (M - 1) :=
        one_le_padicValNat_of_dvd (by omega) (by omega)
      omega
    have he8 : e ≤ 8 * A + 2 := by
      have := hP3 is (by omega) (by omega)
      omega
    have hmatch : ∀ i < K, padicValNat 2 (M - i) = aseq A e i := by
      intro i hi
      unfold aseq
      split_ifs with h1 h2
      · rw [h1, ← hA]
      · have hle := hmax i (by simp; omega)
        have hd := (dominant_exact M i is (by omega) (by omega) (by omega) hle).1
        rw [hd, ← he]
        simp only [ndist, ← hA]
      · exact padicVal_even_index M i hM (by omega) (by omega)
    have he6 : e ≤ 6 * A + 7 := by
      by_cases hA2 : A ≤ 2
      · omega
      · have := hcap is (by omega) (by omega) (by omega)
        omega
    refine ⟨A, e, he1, he8, he6, ?_, ?_, hmatch⟩
    · intro s hs
      have h1 := hmatch (2 * s + 1) (by omega)
      rw [aseq_low A e s hs] at h1
      rw [← h1]
      have := hP3 (2 * s + 1) (by omega) (by omega)
      omega
    · intro s hs3 hs
      have h1 := hmatch (2 * s + 1) (by omega)
      rw [aseq_low A e s hs] at h1
      rw [← h1]
      have := hcap (2 * s + 1) (by omega) (by omega) (by omega)
      omega

theorem Fs_zero (A e : ℕ) : Fs A e 0 = 0 := by simp [Fs]

theorem Fs_mono (A e k l : ℕ) (h : k ≤ l) : Fs A e k ≤ Fs A e l := by
  unfold Fs
  exact sum_le_sum_of_subset (range_mono h)

set_option maxHeartbeats 4000000 in
/-- Pure arithmetic of the two-sided reduction (atoms for the `Fs` values). -/
theorem eg_arith_both (p j p' j' c P P' G N4 Fq Fr Fr' Fj Fj' FQ FR FR' : ℕ)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hj1 : 1 ≤ j) (hj'1 : 1 ≤ j')
    (hP : P = max (p - 2) (j - 1)) (hP' : P' = max (p' - 2) (j' - 1))
    (hG1 : P + P' < 4 * G + 4) (hG2 : 4 * G ≤ P + P')
    (hN1 : p + p' < 4 * N4 + 4) (hN2 : 4 * N4 ≤ p + p') (hc : c ≤ N4 + 3)
    (hodd : (j - 1 + (j' - 1) + 1) / 2 + FQ + 1 + FR + FR' + G ≤
      3 * P / 2 + (j - 1) + Fj + (3 * P' / 2 + (j' - 1) + Fj'))
    (m1 : Fr ≤ FR) (m1' : Fr' ≤ FR') (mq : Fq ≤ FQ) :
    (j + j' + 1) / 2 + Fq + Fr + Fr' + c ≤ 3 * p / 2 + 3 * p' / 2 + j + j' + Fj + Fj' := by
  by_cases h1 : j < p <;> by_cases h2 : j' < p'
  · rw [show P = p - 2 by omega, show P' = p' - 2 by omega] at hodd
    (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (j + j') with h2 | h2 <;> omega)
  · rw [show P = p - 2 by omega, show P' = j' - 1 by omega] at hodd
    (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (j + j') with h2 | h2 <;> omega)
  · rw [show P = j - 1 by omega, show P' = p' - 2 by omega] at hodd
    (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (j + j') with h2 | h2 <;> omega)
  · rw [show P = j - 1 by omega, show P' = j' - 1 by omega] at hodd
    (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (j + j') with h2 | h2 <;> omega)

/-- Model form of the column-count inequality (`a` cancelled): needs `c ≤ (p+p')/4 + 3`. -/
theorem EG_model (A e : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2) (he' : e ≤ 6 * A + 7)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7)
    (p j p' j' : ℕ) (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j')
    (hn : 2 ≤ p + p') (c : ℕ) (hc : c ≤ (p + p') / 4 + 3) :
    (j + j' + 1) / 2 + Fs A e ((j + j' + 1) / 2 - 1) + Fs A e ((p + 1) / 2 - 1) +
        Fs A e ((p' + 1) / 2 - 1) + c ≤
      3 * p / 2 + 3 * p' / 2 + j + j' + Fs A e (j - 1) + Fs A e (j' - 1) := by
  wlog hpp : p' ≤ p generalizing p j p' j'
  · have := this p' j' p j hj' hp' hj hp (by omega) (by omega) (by omega)
    rw [show j' + j = j + j' by ring] at this
    omega
  have hp1 : 1 ≤ p := by omega
  have hj1 : 1 ≤ j := by omega
  by_cases hS0 : p' = 0 ∧ p = j
  · obtain ⟨hp0, hpj⟩ := hS0
    have hj'0 : j' = 0 := by omega
    subst hp0; subst hj'0; subst hpj
    by_cases h2 : p = 2
    · subst h2
      norm_num [Fs_zero]
      omega
    · have hodd := Rlx.coupled_margin_relaxed A e he1 he he' hP3low hcapl (p - 2) (p - 2) 0 0
        (by omega) (by omega) (by omega) (by omega) (by omega) ((p - 2) / 4) (by omega)
      have m1 : Fs A e ((p + 1) / 2 - 1) ≤ Fs A e ((p - 2 + 1) / 2) :=
        Fs_mono A e _ _ (by omega)
      have m2 : Fs A e ((p + 0 + 1) / 2 - 1) ≤ Fs A e ((p - 2 + 0 + 1) / 2) :=
        Fs_mono A e _ _ (by omega)
      have m3 : Fs A e (p - 2) ≤ Fs A e (p - 1) := Fs_mono A e _ _ (by omega)
      have h3 : Fs A e ((0 + 1) / 2 - 1) = 0 := by
        rw [show (0 + 1) / 2 - 1 = 0 by omega]; exact Fs_zero A e
      have h4 : Fs A e (0 - 1) = 0 := by
        rw [show 0 - 1 = 0 by omega]; exact Fs_zero A e
      have h5 : Fs A e ((0 + 1) / 2) = 0 := by
        rw [show (0 + 1) / 2 = 0 by omega]; exact Fs_zero A e
      have h6 : Fs A e 0 = 0 := Fs_zero A e
      rw [h5] at hodd
      omega
  · by_cases hp0 : p' = 0
    · -- one side empty, paired: `P = p - 2`, `J = j - 1`
      have hj'0 : j' = 0 := by omega
      subst hp0; subst hj'0
      have hpj : j < p := by omega
      by_cases h2 : p = 2
      · subst h2
        have hj1' : j = 1 := by omega
        subst hj1'
        norm_num [Fs_zero]
        omega
      · have hodd := Rlx.coupled_margin_relaxed A e he1 he he' hP3low hcapl (p - 2) (j - 1) 0 0
          (by omega) (by omega) (by omega) (by omega) (by omega) ((p - 2) / 4) (by omega)
        have m1 : Fs A e ((p + 1) / 2 - 1) ≤ Fs A e ((p - 2 + 1) / 2) :=
          Fs_mono A e _ _ (by omega)
        have m2 : Fs A e ((j + 0 + 1) / 2 - 1) ≤ Fs A e ((j - 1 + 0 + 1) / 2) :=
          Fs_mono A e _ _ (by omega)
        have h3 : Fs A e ((0 + 1) / 2 - 1) = 0 := by
          rw [show (0 + 1) / 2 - 1 = 0 by omega]; exact Fs_zero A e
        have h4 : Fs A e (0 - 1) = 0 := by
          rw [show 0 - 1 = 0 by omega]; exact Fs_zero A e
        have h5 : Fs A e ((0 + 1) / 2) = 0 := by
          rw [show (0 + 1) / 2 = 0 by omega]; exact Fs_zero A e
        rw [h5] at hodd
        omega
    · -- both sides nonempty
      have hj'1 : 1 ≤ j' := by omega
      by_cases hsmall : p ≤ 2 ∧ j = 1 ∧ p' ≤ 2 ∧ j' = 1
      · obtain ⟨h1, h2, h3, h4⟩ := hsmall
        subst h2; subst h4
        interval_cases p <;> interval_cases p' <;> norm_num [Fs_zero] <;> omega
      · obtain ⟨P, hPd⟩ : ∃ P, P = max (p - 2) (j - 1) := ⟨_, rfl⟩
        obtain ⟨P', hP'd⟩ : ∃ P', P' = max (p' - 2) (j' - 1) := ⟨_, rfl⟩
        have hJP : j - 1 ≤ P := by omega
        have hPJ : P ≤ 2 * (j - 1) := by omega
        have hJP' : j' - 1 ≤ P' := by omega
        have hPJ' : P' ≤ 2 * (j' - 1) := by omega
        have hPP : 0 < P + P' := by omega
        have m1 : Fs A e ((p + 1) / 2 - 1) ≤ Fs A e ((P + 1) / 2) := Fs_mono A e _ _ (by omega)
        have m1' : Fs A e ((p' + 1) / 2 - 1) ≤ Fs A e ((P' + 1) / 2) := Fs_mono A e _ _ (by omega)
        have mq : Fs A e ((j + j' + 1) / 2 - 1) ≤ Fs A e ((j - 1 + (j' - 1) + 1) / 2) :=
          Fs_mono A e _ _ (by omega)
        obtain ⟨G, hGd⟩ : ∃ G, G = (P + P') / 4 := ⟨_, rfl⟩
        obtain ⟨N4, hN4d⟩ : ∃ N4, N4 = (p + p') / 4 := ⟨_, rfl⟩
        have hG1 : P + P' < 4 * G + 4 := by omega
        have hG2 : 4 * G ≤ P + P' := by omega
        have hN1 : p + p' < 4 * N4 + 4 := by omega
        have hN2 : 4 * N4 ≤ p + p' := by omega
        have hc' : c ≤ N4 + 3 := by rw [hN4d]; exact hc
        have hodd := Rlx.coupled_margin_relaxed A e he1 he he' hP3low hcapl P (j - 1) P' (j' - 1)
          hJP hPJ hJP' hPJ' hPP G hG2
        exact eg_arith_both p j p' j' c P P' G N4 _ _ _ _ _ _ _ _ hj hp hj' hp' hj1 hj'1 hPd hP'd
          hG1 hG2 hN1 hN2 hc' hodd m1 m1' mq

/-- `⌊log₂ (2n+1)⌋ + 1 ≤ ⌊n/4⌋ + 3` for `n ≥ 2`. -/
theorem log_bound (n : ℕ) (hn : 2 ≤ n) : Nat.log 2 (2 * n + 1) + 1 ≤ n / 4 + 3 := by
  have h1 : 2 ^ Nat.log 2 (2 * n + 1) ≤ 2 * n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hL : 1 ≤ Nat.log 2 (2 * n + 1) := by
    apply Nat.le_log_of_pow_le (by norm_num)
    omega
  obtain ⟨x, hx⟩ : ∃ x, Nat.log 2 (2 * n + 1) = x + 1 := ⟨Nat.log 2 (2 * n + 1) - 1, by omega⟩
  rw [hx, pow_succ] at h1
  have key : ∀ y : ℕ, 4 * y ≤ 2 ^ y + 4 := by
    intro y
    induction y with
    | zero => norm_num
    | succ y ih =>
      rw [pow_succ]
      rcases Nat.lt_or_ge y 3 with h | h
      · interval_cases y <;> norm_num
      · have : 4 ≤ 2 ^ y := by
          calc 4 ≤ 2 ^ 2 := by norm_num
            _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  have := key x
  omega

/-- The shift `F_m (k+1) = v₂ m + F_{m-1} k`. -/
theorem v2_descFactorial_shift (m k : ℕ) (hm1 : 1 ≤ m) (hk : k + 1 ≤ m) :
    padicValNat 2 (m.descFactorial (k + 1)) =
      padicValNat 2 m + padicValNat 2 ((m - 1).descFactorial k) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  rw [Nat.succ_descFactorial_succ, padicValNat.mul (by omega)
    (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)]
  simp

/-- **`EG_bound` for `a ≥ 3`**: the column-count inequality for even `m` with `8 ∣ m`. -/
theorem EG_bound_core (m : ℕ) (hm1 : 1 ≤ m) (hm : m % 2 = 0)
    (ha3 : 3 ≤ padicValNat 2 m)
    (hcapE : ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    (p p' j j' : ℕ) (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j')
    (hn : 2 ≤ p + p') (hjj : 1 ≤ j + j') (hjm : j ≤ m) (hjm' : j' ≤ m) :
    (j + j' + 1) / 2 + padicValNat 2 (m.descFactorial ((j + j' + 1) / 2)) +
        padicValNat 2 (m.descFactorial ((p + 1) / 2)) +
        padicValNat 2 (m.descFactorial ((p' + 1) / 2)) +
        (Nat.log 2 (2 * (p + p') + 1) + 1) ≤
      3 * p / 2 + 3 * p' / 2 + j + padicValNat 2 (m.descFactorial j) +
        j' + padicValNat 2 (m.descFactorial j') + padicValNat 2 m := by
  have h8 : 8 ∣ m := by
    have : 2 ^ 3 ∣ m := (padicValNat_dvd_iff_le (by omega)).2 ha3
    simpa using this
  have hm8 : m % 8 = 0 := by omega
  -- the odd window for `M = m - 1`
  have hM : (m - 1) % 2 = 1 := by omega
  have hP3 : ∀ i, 1 ≤ i → i < m - 1 → padicValNat 2 (m - 1 - i) ≤ 4 * i - 2 := by
    intro i hi1 him
    rcases Nat.even_or_odd i with he | ho
    · have hnd : ¬ 2 ∣ m - 1 - i := by obtain ⟨r, rfl⟩ := he; omega
      rw [padicValNat.eq_zero_of_not_dvd hnd]; omega
    · by_cases h7 : 7 ≤ i
      · have := hcapE (i + 1) (by omega) (by obtain ⟨r, rfl⟩ := ho; omega) (by omega)
        rw [show m - 1 - i = m - (i + 1) by omega]; omega
      · have hi' : i = 1 ∨ i = 3 ∨ i = 5 := by obtain ⟨r, rfl⟩ := ho; omega
        rw [show m - 1 - i = m - (i + 1) by omega]
        have hne : m - (i + 1) ≠ 0 := by omega
        have hlt : padicValNat 2 (m - (i + 1)) < 3 := by
          by_contra hcon
          have h8' : 2 ^ 3 ∣ m - (i + 1) := (padicValNat_dvd_iff_le hne).2 (by omega)
          have h8'' : 8 ∣ m - (i + 1) := by simpa using h8'
          rcases hi' with rfl | rfl | rfl <;> omega
        rcases hi' with rfl | rfl | rfl
        · by_contra hcon
          have h4 : 2 ^ 2 ∣ m - (1 + 1) := (padicValNat_dvd_iff_le hne).2 (by omega)
          have h4' : 4 ∣ m - (1 + 1) := by simpa using h4
          omega
        · omega
        · by_contra hcon
          have h4 : 2 ^ 2 ∣ m - (5 + 1) := (padicValNat_dvd_iff_le hne).2 (by omega)
          have h4' : 4 ∣ m - (5 + 1) := by simpa using h4
          omega
  have hcap : ∀ i, 7 ≤ i → i % 2 = 1 → i < m - 1 → padicValNat 2 (m - 1 - i) ≤ 3 * i + 4 := by
    intro i hi7 hio him
    have := hcapE (i + 1) (by omega) (by omega) (by omega)
    rw [show m - 1 - i = m - (i + 1) by omega]; omega
  obtain ⟨A, e, he1, he, he', hP3low, hcapl, hF⟩ :=
    window_model_rlx (m - 1) hM hP3 hcap (max j j' - 1) (by omega)
  -- `F` values
  have hFx : ∀ x, 1 ≤ x → x ≤ max j j' →
      padicValNat 2 (m.descFactorial x) = padicValNat 2 m + Fs A e (x - 1) := by
    intro x hx1 hx2
    obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
    rw [v2_descFactorial_shift m k hm1 (by omega), hF k (by omega)]
    simp
  have hmod := EG_model A e he1 he he' hP3low hcapl p j p' j' hj hp hj' hp' hn
    (Nat.log 2 (2 * (p + p') + 1) + 1) (log_bound (p + p') hn)
  have hF0 : padicValNat 2 (m.descFactorial 0) = 0 := by simp
  have hFs0 : Fs A e (0 - 1) = 0 := by rw [show 0 - 1 = 0 by omega]; exact Fs_zero A e
  have hq := hFx ((j + j' + 1) / 2) (by omega) (by omega)
  by_cases hp0 : p = 0
  · have hj0 : j = 0 := by omega
    have e1 : (p + 1) / 2 = 0 := by omega
    subst hj0
    have hr' := hFx ((p' + 1) / 2) (by omega) (by omega)
    have hj'x := hFx j' (by omega) (by omega)
    rw [e1] at hmod ⊢
    omega
  · by_cases hp'0 : p' = 0
    · have hj'0 : j' = 0 := by omega
      have e1 : (p' + 1) / 2 = 0 := by omega
      subst hj'0
      have hr := hFx ((p + 1) / 2) (by omega) (by omega)
      have hjx := hFx j (by omega) (by omega)
      rw [e1] at hmod ⊢
      omega
    · have hr := hFx ((p + 1) / 2) (by omega) (by omega)
      have hr' := hFx ((p' + 1) / 2) (by omega) (by omega)
      have hjx := hFx j (by omega) (by omega)
      have hj'x := hFx j' (by omega) (by omega)
      omega

end KrawDev
