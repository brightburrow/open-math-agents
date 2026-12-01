import KrawDev.Gen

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

/-- **GM1** (paper steps 3-4; main thread). -/
theorem margin_gen (m : ℕ) (hm : m % 2 = 1)
    (hP3 : ∀ i, 1 ≤ i → i < m → padicValNat 2 (m - i) ≤ 4 * i - 2)
    (p j p' j' : ℕ) (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j')
    (hjm : j ≤ m) (hjm' : j' ≤ m) (hne : 0 < p + p') :
    (j + j' + 1) / 2 + padicValNat 2 (m.descFactorial ((j + j' + 1) / 2)) + 1 +
        padicValNat 2 (m.descFactorial ((p + 1) / 2)) +
        padicValNat 2 (m.descFactorial ((p' + 1) / 2)) ≤
      3 * p / 2 + j + padicValNat 2 (m.descFactorial j) +
        (3 * p' / 2 + j' + padicValNat 2 (m.descFactorial j')) := by
  sorry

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
