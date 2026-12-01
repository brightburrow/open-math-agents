import KrawDev.Gen
import KrawDev.Dominant
import KrawDev.CoupledFinal

/-!
# GM. The general margin inequality (odd `m`)

`F k = v₂ (m (m-1) ⋯ (m-k+1))`. With the exact margin identity (G1, G2), every non-leading term of
`∑_S N S h N Sᶜ g` beats the leading valuation iff
`E = ∑_s [⌊3p_s/2⌋ + j_s + F j_s - F ⌈p_s/2⌉] - ⌈J/2⌉ - F ⌈J/2⌉ ≥ 1`.
**GM1** proves `E ≥ 1` from `P3 : v₂(m - i) ≤ 4i - 2` (checked numerically on 3,586 odd `m`
satisfying P3, including extreme lopsided ones; worst case `E = 1`).
**GM2** derives P3 from the weight condition via G4 (`i` odd) or parity (`i` even).
-/

namespace KrawDev

/-- On a window `[0, K)` with `K ≤ m`, the valuations `v₂(m - i)` agree with a model sequence
`aseq A e` satisfying the hypotheses of GC1. -/
theorem window_model (m : ℕ) (hm : m % 2 = 1)
    (hP3 : ∀ i, 1 ≤ i → i < m → padicValNat 2 (m - i) ≤ 4 * i - 2)
    (hcap : ∀ i, 3 ≤ i → i % 2 = 1 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1) (K : ℕ) (hK : K ≤ m) :
    ∃ A e, 1 ≤ e ∧ e ≤ 8 * A + 2 ∧ e ≤ 6 * A + 4 ∧ (∀ i, 1 ≤ i → aseq A e i ≤ 4 * i - 2) ∧
      (∀ i, 1 ≤ i → aseq A e i ≤ 3 * i + 1) ∧
      ∀ k ≤ K, padicValNat 2 (m.descFactorial k) = Fs A e k := by
  -- it suffices to match the sequences on the window
  suffices hseq : ∃ A e, 1 ≤ e ∧ e ≤ 8 * A + 2 ∧ e ≤ 6 * A + 4 ∧ (∀ i, 1 ≤ i → aseq A e i ≤ 4 * i - 2) ∧
      (∀ i, 1 ≤ i → aseq A e i ≤ 3 * i + 1) ∧ ∀ i < K, padicValNat 2 (m - i) = aseq A e i by
    obtain ⟨A, e, h1, h2, h2', h3, h3', h4⟩ := hseq
    refine ⟨A, e, h1, h2, h2', h3, h3', fun k hk => ?_⟩
    rw [descFactorial_padicVal_sum m k (by omega), Fs]
    exact Finset.sum_congr rfl fun i hi => h4 i (by simp at hi; omega)
  by_cases hK2 : K ≤ 1
  · refine ⟨0, 1, le_refl _, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · intro i hi
      unfold aseq
      split_ifs with h1 h2
      · omega
      · have : min (padicValNat 2 (ndist i (2 * 0 + 1))) 1 ≤ 1 := min_le_right _ _
        omega
      · omega
    · intro i hi
      unfold aseq
      split_ifs with h1 h2
      · omega
      · have : min (padicValNat 2 (ndist i (2 * 0 + 1))) 1 ≤ 1 := min_le_right _ _
        omega
      · omega
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have h0 : padicValNat 2 m = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
      simp [aseq, h0]
  · -- dominant odd index on the window
    have hne : ((Finset.range K).filter (fun i => i % 2 = 1)).Nonempty :=
      ⟨1, by simp; omega⟩
    obtain ⟨is, his, hmax⟩ := Finset.exists_max_image _ (fun i => padicValNat 2 (m - i)) hne
    simp only [Finset.mem_filter, Finset.mem_range] at his
    obtain ⟨A, hA⟩ : ∃ A, is = 2 * A + 1 := ⟨is / 2, by omega⟩
    set e := padicValNat 2 (m - is) with he
    have hm2 : 2 ≤ m := by omega
    have he1 : 1 ≤ e := by
      have h1 := hmax 1 (by simp; omega)
      have : 1 ≤ padicValNat 2 (m - 1) :=
        one_le_padicValNat_of_dvd (by omega) (by omega)
      omega
    have he8 : e ≤ 8 * A + 2 := by
      have := hP3 is (by omega) (by omega)
      omega
    have hmatch : ∀ i < K, padicValNat 2 (m - i) = aseq A e i := by
      intro i hi
      unfold aseq
      split_ifs with h1 h2
      · rw [h1, ← hA]
      · have hle := hmax i (by simp; omega)
        have hd := (dominant_exact m i is (by omega) (by omega) (by omega) hle).1
        rw [hd, ← he]
        simp only [ndist, ← hA]
      · exact padicVal_even_index m i hm (by omega) (by omega)
    have he6 : e ≤ 6 * A + 4 := by
      by_cases hA : A = 0
      · omega
      · have := hcap is (by omega) (by omega) (by omega)
        omega
    refine ⟨A, e, he1, he8, he6, ?_, ?_, hmatch⟩
    · intro i hi
      by_cases hiK : i < K
      · rw [← hmatch i hiK]
        exact hP3 i hi (by omega)
      · unfold aseq
        split_ifs with h1 h2
        · omega
        · have : min (padicValNat 2 (ndist i (2 * A + 1))) e ≤ e := min_le_right _ _
          omega
        · omega
    · intro i hi
      by_cases hiK : i < K
      · rw [← hmatch i hiK]
        by_cases hi2 : i % 2 = 0
        · rw [padicVal_even_index m i hm hi2 (by omega)]
          omega
        · by_cases hi1 : i = 1
          · subst hi1
            have := hP3 1 le_rfl (by omega)
            omega
          · exact hcap i (by omega) (by omega) (by omega)
      · unfold aseq
        split_ifs with h1 h2
        · omega
        · have : min (padicValNat 2 (ndist i (2 * A + 1))) e ≤ e := min_le_right _ _
          omega
        · omega

set_option maxHeartbeats 1000000 in
/-- **GM1** (from GC1 via `window_model`). -/
theorem margin_gen (m : ℕ) (hm : m % 2 = 1)
    (hP3 : ∀ i, 1 ≤ i → i < m → padicValNat 2 (m - i) ≤ 4 * i - 2)
    (hcap : ∀ i, 3 ≤ i → i % 2 = 1 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    (p j p' j' : ℕ) (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j')
    (hjm : j ≤ m) (hjm' : j' ≤ m) (hne : 0 < p + p') :
    (j + j' + 1) / 2 + padicValNat 2 (m.descFactorial ((j + j' + 1) / 2)) + 1 +
        padicValNat 2 (m.descFactorial ((p + 1) / 2)) +
        padicValNat 2 (m.descFactorial ((p' + 1) / 2)) ≤
      3 * p / 2 + j + padicValNat 2 (m.descFactorial j) +
        (3 * p' / 2 + j' + padicValNat 2 (m.descFactorial j')) := by
  obtain ⟨A, e, he1, he, he6, hP3', hcapA, hF⟩ :=
    window_model m hm hP3 hcap (max j j') (max_le hjm hjm')
  have h := coupled_margin_cap A e he1 he he6 hP3' hcapA p j p' j' hj hp hj' hp' hne
  rw [hF _ (by omega), hF _ (by omega), hF _ (by omega), hF _ (by omega), hF _ (by omega)]
  exact h

/-- **GM2** P3 from the weight condition (`n = 4m`, `m` odd). -/
theorem p3_of_weights (m : ℕ) (hm : m % 2 = 1)
    (hw : ∀ l, 1 ≤ l → l ≤ 4 * m - 1 → padicValNat 2 ((4 * m - 1).choose l) + 2 ≤ l + l % 2) :
    ∀ i, 1 ≤ i → i < m → padicValNat 2 (m - i) ≤ 4 * i - 2 := by
  intro i hi1 him
  rcases Nat.even_or_odd i with he | ho
  · -- `i` even: `m - i` is odd
    have hnd : ¬ 2 ∣ m - i := by obtain ⟨r, rfl⟩ := he; omega
    rw [padicValNat.eq_zero_of_not_dvd hnd]
    exact Nat.zero_le _
  · -- `i` odd: G4 with `n = 4m`, `i₀ = i`, `e = v₂(m - i)`, then the weight at `l = 4i`
    have hvi : padicValNat 2 i = 0 :=
      padicValNat.eq_zero_of_not_dvd (by obtain ⟨r, rfl⟩ := ho; omega)
    have hdvd : 2 ^ (padicValNat 2 (m - i) + 2) ∣ 4 * m - 4 * i := by
      have e4 : 4 * m - 4 * i = (m - i) * 4 := by omega
      rw [e4, pow_add]
      exact mul_dvd_mul pow_padicValNat_dvd (by norm_num)
    have hk := kummer_label_bound (4 * m) i (padicValNat 2 (m - i)) hi1 (by omega) hdvd
    have hwi := hw (4 * i) (by omega) (by omega)
    have h0 : 4 * i % 2 = 0 := by omega
    omega

end KrawDev
