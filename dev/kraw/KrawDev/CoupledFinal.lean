import KrawDev.CoreLow
import KrawDev.CoreHigh
import KrawDev.CoreHighHi

/-!
# GC1′. The coupled margin under the strengthened cap (P3′)

GC1 with only P3 is false (dev/kraw/scans/GC1_counterexample.md: two spikes at the P3 cap).
Under the cap `v₂(n - t) ≤ 3t/4 + 3` (t ≡ 4 mod 8), i.e. `v₂(m - i) ≤ 3i + 1` for odd `i ≥ 3`,
the primary spike satisfies `e ≤ 3 i* + 1 = 6A + 4`, which leaves slack `≥ i* - 3` against
every secondary spike (dev/kraw/scans/P3prime.md). This file assembles GC1′ from the cores:
`core_low_full` (CoreLow), `core_high_lo_small` (j' ≤ 1, CoreHigh), `core_high_lo_big`
(j' ≥ 2, below), `core_high_hi'` (CoreHighHi).
-/

namespace KrawDev

/-- **CH2** `core_high_lo` for `j' ≥ 2` under the cap `e ≤ 6A + 4`. -/
theorem core_high_lo_big (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (he' : e ≤ 6 * A + 4)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) (hj'A : j' ≤ 2 * A + 1)
    (hj'2 : 2 ≤ j') :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  -- With `e ≤ 6A + 4` the crude bounds `Ψ A ≤ 2A`, `Ψ B ≤ 2B`, `B ≤ Ψ B` suffice:
  -- the slack is `4Br + 3ρ + κ + ⌊3j'/2⌋ + Bj ≥ 0`.
  have hr : 2 * A + 2 ≤ (p + 1) / 2 := le_trans hu (min_le_left _ _)
  have hq : 2 * A + 2 ≤ (j + j' + 1) / 2 := le_trans hu (min_le_right _ _)
  rw [Fm_high_eq A e _ hq, Fm_high_eq A e _ hr, Fm_high_eq A e j (by omega)]
  have hside : Fm A e ((p' + 1) / 2) ≤ Fm A e j' := by
    unfold Fm
    rw [if_pos (by omega), if_pos hj'A]
    unfold Mlow
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hA := psic_le_two e A
  have hBq := psic_le_two e (((j + j' + 1) / 2 - (2 * A + 2)) / 2)
  have hBr := psic_le_two e (((p + 1) / 2 - (2 * A + 2)) / 2)
  have hBj : (j - (2 * A + 2)) / 2 ≤ Psic e ((j - (2 * A + 2)) / 2) := by
    rw [psic_formula e _ he1]
    omega
  omega

/-- **CH2s** `core_high_lo` for `j' ≥ 2` when `A ≤ 2` (no cap on `e`, only `e ≤ 8A + 2`):
`⌊3j'/2⌋ ≥ 3` absorbs the extra `e - (6A + 4) ≤ 2A - 2`. Needed for `hcap7`. -/
theorem core_high_lo_big_s2 (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hA2 : A ≤ 2)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) (hj'A : j' ≤ 2 * A + 1)
    (hj'2 : 2 ≤ j') :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hr : 2 * A + 2 ≤ (p + 1) / 2 := le_trans hu (min_le_left _ _)
  have hq : 2 * A + 2 ≤ (j + j' + 1) / 2 := le_trans hu (min_le_right _ _)
  rw [Fm_high_eq A e _ hq, Fm_high_eq A e _ hr, Fm_high_eq A e j (by omega)]
  have hside : Fm A e ((p' + 1) / 2) ≤ Fm A e j' := by
    unfold Fm
    rw [if_pos (by omega), if_pos hj'A]
    unfold Mlow
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hA := psic_le_two e A
  have hBq := psic_le_two e (((j + j' + 1) / 2 - (2 * A + 2)) / 2)
  have hBr := psic_le_two e (((p + 1) / 2 - (2 * A + 2)) / 2)
  have hBj : (j - (2 * A + 2)) / 2 ≤ Psic e ((j - (2 * A + 2)) / 2) := by
    rw [psic_formula e _ he1]
    omega
  omega

/-- **GC1′** -/
theorem coupled_margin_cap (A e : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2) (he' : e ≤ 6 * A + 4 ∨ A ≤ 2)
    (hP3 : ∀ i, 1 ≤ i → aseq A e i ≤ 4 * i - 2) (hcapA : ∀ i, 7 ≤ i → aseq A e i ≤ 3 * i + 1)
    (p j p' j' : ℕ) (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j')
    (hne : 0 < p + p') :
    (j + j' + 1) / 2 + Fs A e ((j + j' + 1) / 2) + 1 + Fs A e ((p + 1) / 2) +
        Fs A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fs A e j + (3 * p' / 2 + j' + Fs A e j') := by
  wlog hjj : j' ≤ j generalizing p j p' j'
  · have := this p' j' p j hj' hp' hj hp (by omega) (by omega)
    rw [show j' + j = j + j' by ring] at this
    omega
  have hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2 := by
    intro s hs
    have := hP3 (2 * s + 1) (by omega)
    rw [aseq_low A e s hs] at this
    omega
  have hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 4 := by
    intro s hs3 hs
    have := hcapA (2 * s + 1) (by omega)
    rw [aseq_low A e s hs] at this
    omega
  simp only [Fs_eq_Fm]
  by_cases hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1
  · exact core_low_full A e p j p' j' he1 he hP3low hcapl hj hp hj' hp' hjj hne hu
  · by_cases hj'A : j' ≤ 2 * A + 1
    · by_cases hj'1 : j' ≤ 1
      · exact core_high_lo_small A e p j p' j' he hj hp hj' hp' hjj (by omega) hj'1
      · rcases he' with he' | hA2
        · exact core_high_lo_big A e p j p' j' he1 he he' hP3low hj hp hj' hp' hjj (by omega)
            hj'A (by omega)
        · exact core_high_lo_big_s2 A e p j p' j' he1 he hA2 hP3low hj hp hj' hp' hjj (by omega)
            hj'A (by omega)
    · exact core_high_hi' A e p j p' j' he1 he hj hp hj' hp' hjj (by omega) (by omega)

end KrawDev
