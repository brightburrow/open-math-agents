import KrawDev.OddRelaxedHigh

/-!
# ORF. `coupled_margin_relaxed`: odd GC1 with the cap `3 i + 4` and a growth term (needs `A ≥ 3`)
-/

namespace KrawDev.Rlx

open Finset KrawDev

theorem coupled_margin_relaxed (A e : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2) (he' : e ≤ 6 * A + 7)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7)
    (p j p' j' : ℕ) (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j')
    (hne : 0 < p + p') (G : ℕ) (hG : 4 * G ≤ p + p') :
    (j + j' + 1) / 2 + Fs A e ((j + j' + 1) / 2) + 1 + Fs A e ((p + 1) / 2) +
        Fs A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fs A e j + (3 * p' / 2 + j' + Fs A e j') := by
  wlog hjj : j' ≤ j generalizing p j p' j'
  · have := this p' j' p j hj' hp' hj hp (by omega) (by omega) (by omega)
    rw [show j' + j = j + j' by ring] at this
    omega
  simp only [Fs_eq_Fm]
  by_cases hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1
  · exact core_low_full A e p j p' j' he1 he hP3low hcapl hj hp hj' hp' hjj G hG hne hu
  · by_cases hj'A : j' ≤ 2 * A + 1
    · by_cases hj'1 : j' ≤ 1
      · exact core_high_lo_small A e p j p' j' he he' hj hp hj' hp' hjj G hG (by omega) hj'1
      · exact core_high_lo_big A e p j p' j' he1 he he' hj hp hj' hp' hjj G hG (by omega)
          hj'A (by omega)
    · exact core_high_hi' A e p j p' j' he1 he he' hj hp hj' hp' hjj G hG (by omega) (by omega)

end KrawDev.Rlx
