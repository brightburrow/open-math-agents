import KrawDev.OddRelaxed

/-!
# ORH. The odd high cores with the relaxed cap and a growth term (see OddRelaxed.lean)
-/

namespace KrawDev.Rlx

open Finset KrawDev

set_option maxHeartbeats 8000000 in
/-- **CH1** `core_high_lo` for `j' ≤ 1`. -/
theorem core_high_lo_small (A e p j p' j' : ℕ) (he : e ≤ 8 * A + 2) (he' : e ≤ 6 * A + 7)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ) (hG : 4 * G ≤ p + p')
    (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) (hj'1 : j' ≤ 1) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hr : 2 * A + 2 ≤ (p + 1) / 2 := le_trans hu (min_le_left _ _)
  have hq : 2 * A + 2 ≤ (j + j' + 1) / 2 := le_trans hu (min_le_right _ _)
  have hlow : ∀ k, k ≤ 1 → Fm A e k = 0 := by
    intro k hk
    unfold Fm
    rw [if_pos (by omega), show k / 2 = 0 by omega]
    simp [Mlow]
  rw [Fm_high_eq A e _ hq, Fm_high_eq A e _ hr, Fm_high_eq A e j (by omega),
    hlow ((p' + 1) / 2) (by omega), hlow j' hj'1]
  have hBj : A ≤ (j - (2 * A + 2)) / 2 := by omega
  have hmono := psic_mono e A _ hBj
  have h2r := psic_le_two e (((p + 1) / 2 - (2 * A + 2)) / 2)
  have h2q := psic_le_two e (((j + j' + 1) / 2 - (2 * A + 2)) / 2)
  pomega [p, j, p', j', ((p + 1) / 2 - (2 * A + 2)), ((j + j' + 1) / 2 - (2 * A + 2)), (j - (2 * A + 2))]



end KrawDev.Rlx
