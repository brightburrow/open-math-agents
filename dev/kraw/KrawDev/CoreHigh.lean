import KrawDev.CoreLow
import KrawDev.Valuations

/-!
# CH. Toward `core_high_lo` (`u > i*`, `j' ≤ i*`)

With `P = Ψc_e` (`Psic e`): above `i*`, `Fm k = P A + e + P (B k)`, `B k = (k - (2A+2)) / 2`
(`mlow_full_eq_psic`). `P` is monotone, superadditive and `P x ≤ 2x`.
* **CH1** `j' ≤ 1`: then `B j ≥ A`, so `P (B j) ≥ P A`, and the rest is linear
  (`e ≤ 8A + 2`, `P (B r) ≤ 2 B r`, `P (B q) ≤ 2 B q`).
-/

namespace KrawDev

open Finset

private lemma sum_v_succ_ch (n : ℕ) :
    ∑ t ∈ range n, padicValNat 2 (t + 1) = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    ring

/-- `Ψc_K x ≤ x + v₂ (x!) ≤ 2x`. -/
theorem psic_le_two (K x : ℕ) : Psic K x ≤ 2 * x := by
  have h1 : Psic K x ≤ ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) :=
    sum_le_sum fun _ _ => min_le_left _ _
  have h2 : ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) = x + padicValNat 2 x.factorial := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, sum_v_succ_ch]
  have h3 := padicValNat_two_factorial x
  omega

/-- Above `i*`: `Fm k = Ψc_e A + e + Ψc_e (B k)`. -/
theorem Fm_high_eq (A e k : ℕ) (hk : 2 * A + 2 ≤ k) :
    Fm A e k = Psic e A + e + Psic e ((k - (2 * A + 2)) / 2) := by
  unfold Fm
  rw [if_neg (by omega), mlow_full_eq_psic, ghigh_eq_psic]

/-- **CH1** `core_high_lo` for `j' ≤ 1`. -/
theorem core_high_lo_small (A e p j p' j' : ℕ) (he : e ≤ 8 * A + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) (hj'1 : j' ≤ 1) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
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
  omega

end KrawDev
