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
  (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (j) with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h2 | h2 <;> rcases Nat.mod_two_eq_zero_or_one (j') with h3 | h3 <;> rcases Nat.mod_two_eq_zero_or_one (((p + 1) / 2 - (2 * A + 2))) with h4 | h4 <;> rcases Nat.mod_two_eq_zero_or_one (((j + j' + 1) / 2 - (2 * A + 2))) with h5 | h5 <;> rcases Nat.mod_two_eq_zero_or_one ((j - (2 * A + 2))) with h6 | h6 <;> omega)



theorem padicValNat_add_two_le (A : ℕ) (hA : 3 ≤ A) : padicValNat 2 A + 2 ≤ A := by
  have hA0 : A ≠ 0 := by omega
  have h1 : 2 ^ padicValNat 2 A ∣ A := pow_padicValNat_dvd
  have h2 : 2 ^ padicValNat 2 A ≤ A := Nat.le_of_dvd (by omega) h1
  have key : ∀ v : ℕ, 2 ≤ v → v + 2 ≤ 2 ^ v := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => norm_num
    | succ v hv ih => rw [pow_succ]; omega
  by_cases hv : 2 ≤ padicValNat 2 A
  · have := key _ hv; omega
  · omega

theorem psic_succ_le (K x : ℕ) : Psic K (x + 1) ≤ Psic K x + (1 + padicValNat 2 (x + 1)) := by
  unfold Psic
  rw [sum_range_succ]
  have := min_le_left (1 + padicValNat 2 (x + 1)) K
  omega

set_option maxHeartbeats 8000000 in
/-- **CH2** `core_high_lo` for `j' ≥ 2` under the relaxed cap `e ≤ 6A + 7` (needs `A ≥ 3`). -/
theorem core_high_lo_big (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (he' : e ≤ 6 * A + 7)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ)
    (hG : 4 * G ≤ p + p')
    (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) (hj'A : j' ≤ 2 * A + 1)
    (hj'2 : 2 ≤ j') :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hr : 2 * A + 2 ≤ (p + 1) / 2 := le_trans hu (min_le_left _ _)
  have hq : 2 * A + 2 ≤ (j + j' + 1) / 2 := le_trans hu (min_le_right _ _)
  rw [Fm_high_eq A e _ hq, Fm_high_eq A e _ hr, Fm_high_eq A e j (by omega)]
  have hside : Fm A e ((p' + 1) / 2) ≤ Fm A e j' := by
    unfold Fm
    rw [if_pos (by omega), if_pos hj'A]
    unfold Mlow
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hA : A ≠ 0 → Psic e A + 1 ≤ 2 * A := psic_le_two_sub e A
  have hBq := psic_le_two e (((j + j' + 1) / 2 - (2 * A + 2)) / 2)
  have hBr := psic_le_two e (((p + 1) / 2 - (2 * A + 2)) / 2)
  have hBj : (j - (2 * A + 2)) / 2 ≤ Psic e ((j - (2 * A + 2)) / 2) := psic_ge e _ he1
  have hstep : 1 ≤ A → Psic e A ≤ Psic e (A - 1) + (1 + padicValNat 2 A) := fun hA1 => by
    have := psic_succ_le e (A - 1)
    rwa [show A - 1 + 1 = A by omega] at this
  have hv : 3 ≤ A → padicValNat 2 A + 2 ≤ A := padicValNat_add_two_le A
  have hjm : A - 1 ≤ (j - (2 * A + 2)) / 2 → Psic e (A - 1) ≤ Psic e ((j - (2 * A + 2)) / 2) :=
    fun h => psic_mono e _ _ h
  (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (j) with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h2 | h2 <;> rcases Nat.mod_two_eq_zero_or_one (j') with h3 | h3 <;> rcases Nat.mod_two_eq_zero_or_one (((p + 1) / 2 - (2 * A + 2))) with h4 | h4 <;> rcases Nat.mod_two_eq_zero_or_one (((j + j' + 1) / 2 - (2 * A + 2))) with h5 | h5 <;> rcases Nat.mod_two_eq_zero_or_one ((j - (2 * A + 2))) with h6 | h6 <;> omega)

set_option maxHeartbeats 8000000 in
/-- **CH-hi** (`j' > i*`) with the growth term. -/
theorem core_high_hi' (A e p j p' j' : ℕ) (_he1 : 1 ≤ e) (he : e ≤ 8 * A + 2) (he' : e ≤ 6 * A + 7)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ)
    (hG : 4 * G ≤ p + p')
    (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) (hj'A : 2 * A + 2 ≤ j') :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hr : 2 * A + 2 ≤ (p + 1) / 2 := le_trans hu (min_le_left _ _)
  have hq : 2 * A + 2 ≤ (j + j' + 1) / 2 := le_trans hu (min_le_right _ _)
  have hM : Psic e A ≤ 2 * A := psic_le_two e A
  rw [Fm_high_eq A e _ hq, Fm_high_eq A e _ hr, Fm_high_eq A e j (by omega),
    Fm_high_eq A e j' hj'A]
  have hGq : Psic e (((j + j' + 1) / 2 - (2 * A + 2)) / 2) ≤ Psic e ((j - (2 * A + 2)) / 2) :=
    psic_mono e _ _ (by omega)
  have hGr : Psic e (((p + 1) / 2 - (2 * A + 2)) / 2) ≤ 2 * ((((p + 1) / 2 - (2 * A + 2)) / 2)) :=
    psic_le_two e _
  have hGj' := psic_ge e ((j' - (2 * A + 2)) / 2) _he1
  by_cases hr' : (p' + 1) / 2 ≤ 2 * A + 1
  · have h1 : Fm A e ((p' + 1) / 2) ≤ Psic e A := by
      rw [← mlow_full_eq_psic]; unfold Fm; rw [if_pos hr']; exact mlow_mono' A e _ _ (by omega)
    (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (j) with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h2 | h2 <;> rcases Nat.mod_two_eq_zero_or_one (j') with h3 | h3 <;> rcases Nat.mod_two_eq_zero_or_one (((p + 1) / 2 - (2 * A + 2))) with h4 | h4 <;> rcases Nat.mod_two_eq_zero_or_one ((j' - (2 * A + 2))) with h5 | h5 <;> omega)
  · rw [Fm_high_eq A e _ (by omega)]
    have hGr' : Psic e (((p' + 1) / 2 - (2 * A + 2)) / 2) ≤
        2 * ((((p' + 1) / 2 - (2 * A + 2)) / 2)) := psic_le_two e _
    (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (j) with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h2 | h2 <;> rcases Nat.mod_two_eq_zero_or_one (j') with h3 | h3 <;> rcases Nat.mod_two_eq_zero_or_one (((p + 1) / 2 - (2 * A + 2))) with h4 | h4 <;> rcases Nat.mod_two_eq_zero_or_one ((j' - (2 * A + 2))) with h5 | h5 <;> rcases Nat.mod_two_eq_zero_or_one (((p' + 1) / 2 - (2 * A + 2))) with h6 | h6 <;> omega)

end KrawDev.Rlx
