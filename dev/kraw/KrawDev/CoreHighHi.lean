import KrawDev.CoreHigh

/-!
# CH-hi. core_high_hi (`u > i*`)

`core_high_hi` (`j' > i*`): every `F` value is beyond `i*` except possibly `F r'`; the `e` terms
cancel down to at most one copy, which `⌊3p'/2⌋ + j' ≥ 8A + 6` pays for (`p' ≥ 2r' - 1 ≥ 4A + 3`
when `r' > i*`). Everything else is linear because `Psic e x ≤ 2x`.
-/

namespace KrawDev

open Finset

theorem mlow_mono' (A e x y : ℕ) (h : x ≤ y) : Mlow A e x ≤ Mlow A e y := by
  unfold Mlow
  exact sum_le_sum_of_subset (range_mono h)

/-- **CH-hi** -/
theorem core_high_hi' (A e p j p' j' : ℕ) (_he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) (hj'A : 2 * A + 2 ≤ j') :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hr : 2 * A + 2 ≤ (p + 1) / 2 := le_trans hu (min_le_left _ _)
  have hq : 2 * A + 2 ≤ (j + j' + 1) / 2 := le_trans hu (min_le_right _ _)
  have hM : Psic e A ≤ 2 * A := psic_le_two e A
  rw [Fm_high_eq A e _ hq, Fm_high_eq A e _ hr, Fm_high_eq A e j (by omega), Fm_high_eq A e j' hj'A]
  have hGq : Psic e (((j + j' + 1) / 2 - (2 * A + 2)) / 2) ≤ Psic e ((j - (2 * A + 2)) / 2) :=
    psic_mono e _ _ (by omega)
  have hGr : Psic e (((p + 1) / 2 - (2 * A + 2)) / 2) ≤ 2 * ((((p + 1) / 2 - (2 * A + 2)) / 2)) :=
    psic_le_two e _
  by_cases hr' : (p' + 1) / 2 ≤ 2 * A + 1
  · have h1 : Fm A e ((p' + 1) / 2) ≤ Psic e A := by
      rw [← mlow_full_eq_psic]; unfold Fm; rw [if_pos hr']; exact mlow_mono' A e _ _ (by omega)
    omega
  · rw [Fm_high_eq A e _ (by omega)]
    have hGr' : Psic e (((p' + 1) / 2 - (2 * A + 2)) / 2) ≤
        2 * ((((p' + 1) / 2 - (2 * A + 2)) / 2)) := psic_le_two e _
    omega

end KrawDev
