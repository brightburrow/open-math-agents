import KrawDev.Gen
import KrawDev.GenMarginParts
import KrawDev.GenArith
import KrawDev.Valuations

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

set_option maxHeartbeats 1000000 in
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
  wlog hjj : j' ≤ j generalizing p j p' j'
  · have := this p' j' p j hj' hp' hj hp hjm' hjm (by omega) (by omega)
    rw [show j' + j = j + j' by ring] at this
    omega
  set F : ℕ → ℕ := fun k => padicValNat 2 (m.descFactorial k) with hF
  have hmono : ∀ a b, a ≤ b → b ≤ m → F a + max (padicValNat 2 ((b - a).factorial)) (b / 2 - a / 2) ≤ F b :=
    fun a b hab hb => F_block m hm a b hab hb
  have hleg : ∀ x, padicValNat 2 x.factorial + s2 x = x := padicValNat_two_factorial
  set r := (p + 1) / 2
  set r' := (p' + 1) / 2
  set q := (j + j' + 1) / 2
  have hw : max r q ≤ j := by omega
  have hr' : r' ≤ j' := by omega
  have h1 := hmono (max r q) j hw hjm
  have h2 := hmono r' j' hr' hjm'
  have h1a := le_trans (Nat.add_le_add_left (le_max_left _ _) _) h1
  have h1b := le_trans (Nat.add_le_add_left (le_max_right _ _) _) h1
  have h2a := le_trans (Nat.add_le_add_left (le_max_left _ _) _) h2
  have h2b := le_trans (Nat.add_le_add_left (le_max_right _ _) _) h2
  have l1 := hleg (j - max r q)
  have l2 := hleg (j' - r')
  have hu : min r q ≤ m := by omega
  have hFu0 : min r q / 2 = 0 → F (min r q) = 0 := by
    intro h0
    have : min r q = 0 ∨ min r q = 1 := by omega
    rcases this with h | h
    · rw [h]; simp [hF]
    · rw [h]; simp only [hF, Nat.descFactorial_one]
      exact padicValNat.eq_zero_of_not_dvd (by omega)
  have hFu : 1 ≤ min r q / 2 → F (min r q) + 8 + s2 (min r q / 2 - 1) ≤ 10 * (min r q / 2) :=
    fun ho => F_upper m hm hP3 (min r q) hu ho
  have hpos : 0 < p := by omega
  have hB1a : j - max r q ≤ F j - F (max r q) + s2 (j - max r q) := by omega
  have hB1b : j / 2 - max r q / 2 ≤ F j - F (max r q) := by omega
  have hB2a : j' - r' ≤ F j' - F r' + s2 (j' - r') := by omega
  have hB2b : j' / 2 - r' / 2 ≤ F j' - F r' := by omega
  have key := margin_arith p j p' j' (F j - F (max r q)) (F j' - F r') (F (min r q)) hj hp hj' hp'
    hjj hpos hB1a hB1b hB2a hB2b hFu0 hFu
  have hmin : F (min r q) + F (max r q) = F r + F q := by
    rcases le_total r q with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  have e1 : F (max r q) ≤ F j := by omega
  have e2 : F r' ≤ F j' := by omega
  simp only [hF] at hmin e1 e2 key ⊢
  omega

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
