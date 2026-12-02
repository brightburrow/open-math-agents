import KrawDev.CoupledFinal

/-!
# OR. The odd cores with a relaxed cap (`3 i + 4`) and a growth term

`coupled_margin_relaxed`: for `A ≥ 3`, the odd GC1 holds with the cap `e ≤ 6A + 7`,
`w s ≤ 6 s + 7` for `s ≥ 3`, and with a growth term `G` (`4 G ≤ p + p'`) added to the left side.
This is what the even case needs (M = m - 1 shift; `dev/kraw/tasks/even_GC1_task.md`).
-/

namespace KrawDev.Rlx

open Finset KrawDev

theorem psic_ge (K x : ℕ) (hK : 1 ≤ K) : x ≤ Psic K x := by
  rw [psic_formula K x hK]; exact Nat.le_add_right _ _

private lemma sum_v_succ_cl (n : ℕ) :
    ∑ t ∈ range n, padicValNat 2 (t + 1) = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    ring

theorem psic_le_two_sub (K x : ℕ) : x ≠ 0 → Psic K x + 1 ≤ 2 * x := by
  intro hx
  have h1 : Psic K x ≤ ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) :=
    sum_le_sum fun _ _ => min_le_left _ _
  have h2 : ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) = x + padicValNat 2 x.factorial := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, sum_v_succ_cl]
  have h3 := padicValNat_factorial_lt_of_ne_zero 2 hx
  omega

private lemma min_shuffle (a V e : ℕ) : min (1 + min a V) e = min (1 + a) (min (V + 1) e) := by
  simp only [min_def]
  split_ifs <;> omega

private lemma Fm_low (A e k : ℕ) (hk : k ≤ 2 * A + 1) : Fm A e k = Mlow A e (k / 2) := by
  unfold Fm
  rw [if_pos hk]

private lemma Mlow_mono (A e x y : ℕ) (h : x ≤ y) : Mlow A e x ≤ Mlow A e y :=
  sum_le_sum_of_subset (range_mono h)

set_option maxHeartbeats 8000000 in
/-- **CL3** `core_low` when the block is at least as long as the background
(`D = ⌊j/2⌋ - ⌊w/2⌋ ≥ o - 1`) and `j ≤ i*`. -/
theorem core_low_bigD (A e p j p' j' : ℕ) (he1 : 1 ≤ e)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ) (hG : 4 * G ≤ p + p')
    (hne : 0 < p + p') (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1)
    (hjA : j ≤ 2 * A + 1)
    (hD : min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 ≤
      j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hqj : (j + j' + 1) / 2 ≤ j := by omega
  have hrj : (p + 1) / 2 ≤ j := by omega
  rw [Fm_low A e _ (by omega), Fm_low A e ((p + 1) / 2) (by omega),
    Fm_low A e ((p' + 1) / 2) (by omega), Fm_low A e j hjA, Fm_low A e j' (by omega)]
  have hmm : Mlow A e ((j + j' + 1) / 2 / 2) + Mlow A e ((p + 1) / 2 / 2) =
      Mlow A e (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2) +
        Mlow A e (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) := by
    rcases le_total ((p + 1) / 2) ((j + j' + 1) / 2) with h | h
    · rw [min_eq_left h, max_eq_right h, add_comm]
    · rw [min_eq_right h, max_eq_left h]
  have hwj : max ((p + 1) / 2) ((j + j' + 1) / 2) ≤ j := max_le hrj hqj
  have hur := min_le_left ((p + 1) / 2) ((j + j' + 1) / 2)
  have huq := min_le_right ((p + 1) / 2) ((j + j' + 1) / 2)
  have hqw := le_max_right ((p + 1) / 2) ((j + j' + 1) / 2)
  have hrw := le_max_left ((p + 1) / 2) ((j + j' + 1) / 2)
  have huw := min_le_max (a := (p + 1) / 2) (b := (j + j' + 1) / 2)
  have hr'j' := Mlow_mono A e ((p' + 1) / 2 / 2) (j' / 2) (by omega)
  have hblock : Mlow A e (j / 2) = Mlow A e (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) +
      ∑ s ∈ Ico (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) (j / 2),
        min (1 + padicValNat 2 (A - s)) e := by
    unfold Mlow
    rw [sum_range_add_sum_Ico _ (by omega)]
  generalize min ((p + 1) / 2) ((j + j' + 1) / 2) = u at *
  generalize max ((p + 1) / 2) ((j + j' + 1) / 2) = w at *
  by_cases ho : u / 2 = 0
  · have h0 : Mlow A e (u / 2) = 0 := by rw [ho]; simp [Mlow]
    omega
  · have hne' : (range (u / 2)).Nonempty := ⟨0, mem_range.2 (by omega)⟩
    obtain ⟨s0, hs0, hmax⟩ :=
      exists_max_image (range (u / 2)) (fun s => padicValNat 2 (A - s)) hne'
    rw [mem_range] at hs0
    have hup := mlow_upper A e (u / 2) s0 (by omega) hs0 (fun s hs => hmax s (mem_range.2 hs))
    have hsup := psic_superadd (min (padicValNat 2 (A - s0) + 1) e) s0 (u / 2 - 1 - s0)
      (le_min (by omega) he1)
    rw [show s0 + (u / 2 - 1 - s0) = u / 2 - 1 by omega] at hsup
    have hlowb := mlow_block_lower A e s0 (w / 2) (j / 2) he1 (by omega) (by omega) (by omega)
    have hmono := psic_mono (min (padicValNat 2 (A - s0) + 1) e) (u / 2 - 1) (j / 2 - w / 2) hD
    have hm0 := hP3low s0 (by omega)
    have hm0c : 3 ≤ s0 → min (1 + padicValNat 2 (A - s0)) e ≤ 6 * s0 + 7 := fun hs3 =>
      hcapl s0 hs3 (by omega)
    have hKK1 : 1 ≤ min (padicValNat 2 (A - s0) + 1) e := le_min (by omega) he1
    have hsup2 := psic_superadd (min (padicValNat 2 (A - s0) + 1) e) (u / 2 - 1)
      (j / 2 - w / 2 - (u / 2 - 1)) hKK1
    rw [show u / 2 - 1 + (j / 2 - w / 2 - (u / 2 - 1)) = j / 2 - w / 2 by omega] at hsup2
    have hge := psic_ge (min (padicValNat 2 (A - s0) + 1) e) (j / 2 - w / 2 - (u / 2 - 1)) hKK1
    (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (j) with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h2 | h2 <;> rcases Nat.mod_two_eq_zero_or_one (j') with h3 | h3 <;> rcases Nat.mod_two_eq_zero_or_one (u) with h4 | h4 <;> rcases Nat.mod_two_eq_zero_or_one (w) with h5 | h5 <;> omega)

private lemma psic_le_two_cl (K x : ℕ) : Psic K x ≤ 2 * x := by
  have h1 : Psic K x ≤ ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) :=
    sum_le_sum fun _ _ => min_le_left _ _
  have h2 : ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) = x + padicValNat 2 x.factorial := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, sum_v_succ_cl]
  have h3 := padicValNat_two_factorial x
  omega

set_option maxHeartbeats 8000000 in
/-- **CL4 (pure core, `D < o - 1`)**: everything relative to the local dominant `s0` of `[0, o)`,
with `K = m_{s0} = min (1 + v₂ (A - s0)) e`. Checked in C (`dev/kraw/scans`): full search `j ≤ 200`
(all `s0 < o`, `K ≤ 8 s0 + 2`), targeted `j` near `1024, 2048, 4096, 8192` (`s0 ≥ o - 3`,
`K ≥ 8 s0 - 6`, `j' ≤ 12`): min slack `2` (e.g. `p = 2055, j = 2048, p' = j' = 7, s0 = 513,
K = 4106`). Both the P3 constraint below `s0` and the exact `j'`-side are needed: without them it
fails at `s0 = 32, K = 258` and at `s0 = 257, K = 2058, j' = 4`. **It is false with only `K ≤ 8 s0 + 2`** (local dominant at the P3 cap plus a
secondary spike: `s0 = 2 + 2^17`, `K = 8 s0 + 2` gives `-3`); under the cap `K ≤ 6 s0 + 4` the slack
is `≥ 2 s0 - 2` (`dev/kraw/scans/cl4_big.py`). -/
theorem core_low_smallD_pure (K s0 p j p' j' : ℕ) (hK1 : 1 ≤ K) (hK : K ≤ 8 * s0 + 2)
    (hKc : K ≤ 6 * s0 + 7)
    (hP3s : ∀ s, s < s0 → min (1 + padicValNat 2 (s0 - s)) K ≤ 8 * s + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ) (hG : 4 * G ≤ p + p')
    (hs0 : s0 < min ((p + 1) / 2) ((j + j' + 1) / 2) / 2)
    (hD : j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 <
      min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1) :
    (j + j' + 1) / 2 + 1 + K + Psic K s0 +
        Psic K (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) +
        Psic K (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) + G ≤
      3 * p / 2 + j + (3 * p' / 2 + j') + Psic K (j / 2 - 1 - s0) +
        ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2),
          (if s = s0 then K else min (1 + padicValNat 2 (ndist s s0)) K) := by
  -- With `K ≤ 6 s0 + 4` crude bounds suffice: `Ψc ≤ 2x`, the block term dominates the `w'`-term
  -- (`w ≤ j`), and `j + j' ≥ 2q - 1 ≥ 4o - 1`, `p ≥ j`.
  have hqj : (j + j' + 1) / 2 ≤ j := by omega
  have hrj : (p + 1) / 2 ≤ j := by omega
  have hwj : max ((p + 1) / 2) ((j + j' + 1) / 2) ≤ j := max_le hrj hqj
  have hur := min_le_left ((p + 1) / 2) ((j + j' + 1) / 2)
  have huq := min_le_right ((p + 1) / 2) ((j + j' + 1) / 2)
  have hsup := psic_superadd K s0 (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) hK1
  rw [show s0 + (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) =
    min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 by omega] at hsup
  have hlt := psic_le_two_sub K (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1)
  have hblk := psic_superadd K (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0)
    (j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) hK1
  rw [show max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0 +
    (j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) = j / 2 - 1 - s0 by omega] at hblk
  have hge := psic_ge K (j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) hK1
  have hside : j' / 2 - (p' + 1) / 2 / 2 ≤ ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2),
      (if s = s0 then K else min (1 + padicValNat 2 (ndist s s0)) K) := by
    have h1 := Finset.card_nsmul_le_sum (Ico ((p' + 1) / 2 / 2) (j' / 2))
      (fun s => if s = s0 then K else min (1 + padicValNat 2 (ndist s s0)) K) 1 (by
        intro s _
        split_ifs
        · exact hK1
        · exact le_min (by omega) hK1)
    simpa using h1
  have huw := min_le_max (a := (p + 1) / 2) (b := (j + j' + 1) / 2)
  have hqw := le_max_right ((p + 1) / 2) ((j + j' + 1) / 2)
  have hrw := le_max_left ((p + 1) / 2) ((j + j' + 1) / 2)
  have hsum : min ((p + 1) / 2) ((j + j' + 1) / 2) + max ((p + 1) / 2) ((j + j' + 1) / 2) =
      (p + 1) / 2 + (j + j' + 1) / 2 := min_add_max _ _
  generalize min ((p + 1) / 2) ((j + j' + 1) / 2) = u at *
  generalize max ((p + 1) / 2) ((j + j' + 1) / 2) = w at *
  (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (j) with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h2 | h2 <;> rcases Nat.mod_two_eq_zero_or_one (j') with h3 | h3 <;> rcases Nat.mod_two_eq_zero_or_one (u) with h4 | h4 <;> rcases Nat.mod_two_eq_zero_or_one (w) with h5 | h5 <;> omega)

/-- `core_low` when `j ≤ i*` and `D < o - 1`, from CL4. -/
theorem core_low_smallD (A e p j p' j' : ℕ) (he1 : 1 ≤ e)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ) (hG : 4 * G ≤ p + p')
    (hjA : j ≤ 2 * A + 1)
    (hD : j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 <
      min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hqj : (j + j' + 1) / 2 ≤ j := by omega
  have hrj : (p + 1) / 2 ≤ j := by omega
  rw [Fm_low A e _ (by omega), Fm_low A e ((p + 1) / 2) (by omega),
    Fm_low A e ((p' + 1) / 2) (by omega), Fm_low A e j hjA, Fm_low A e j' (by omega)]
  have hmm : Mlow A e ((j + j' + 1) / 2 / 2) + Mlow A e ((p + 1) / 2 / 2) =
      Mlow A e (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2) +
        Mlow A e (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) := by
    rcases le_total ((p + 1) / 2) ((j + j' + 1) / 2) with h | h
    · rw [min_eq_left h, max_eq_right h, add_comm]
    · rw [min_eq_right h, max_eq_left h]
  have hwj : max ((p + 1) / 2) ((j + j' + 1) / 2) ≤ j := max_le hrj hqj
  have huw := min_le_max (a := (p + 1) / 2) (b := (j + j' + 1) / 2)
  have hblock : Mlow A e (j / 2) = Mlow A e (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) +
      ∑ s ∈ Ico (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) (j / 2),
        min (1 + padicValNat 2 (A - s)) e := by
    unfold Mlow
    rw [sum_range_add_sum_Ico _ (by omega)]
  have hside : Mlow A e (j' / 2) = Mlow A e ((p' + 1) / 2 / 2) +
      ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2), min (1 + padicValNat 2 (A - s)) e := by
    unfold Mlow
    rw [sum_range_add_sum_Ico _ (by omega)]
  -- the local dominant of `[0, o)`
  have ho : 1 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 := by omega
  have hoA : min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 ≤ A := by
    have := min_le_left ((p + 1) / 2) ((j + j' + 1) / 2)
    omega
  have hne' : (range (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2)).Nonempty :=
    ⟨0, mem_range.2 (by omega)⟩
  obtain ⟨s0, hs0, hmax⟩ := exists_max_image (range (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2))
    (fun s => padicValNat 2 (A - s)) hne'
  rw [mem_range] at hs0
  have hup := mlow_upper A e _ s0 hoA hs0 (fun s hs => hmax s (mem_range.2 hs))
  have hmK : min (1 + padicValNat 2 (A - s0)) e = min (padicValNat 2 (A - s0) + 1) e := by
    rw [add_comm]
  have hK1 : 1 ≤ min (padicValNat 2 (A - s0) + 1) e := le_min (by omega) he1
  have hK8 : min (padicValNat 2 (A - s0) + 1) e ≤ 8 * s0 + 2 := by rw [← hmK]; exact hP3low s0 (by omega)
  have hP3s : ∀ s, s < s0 → min (1 + padicValNat 2 (s0 - s)) (min (padicValNat 2 (A - s0) + 1) e) ≤ 8 * s + 2 := by
    intro s hs
    have h1 := (dominant_exact A s s0 (by omega) (by omega) (by omega)
      (hmax s (mem_range.2 (by omega)))).1
    rw [if_pos (by omega)] at h1
    have h2 := hP3low s (by omega)
    rw [h1, min_shuffle] at h2
    exact h2
  have hblk := block_lower_exact A e s0 (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) (j / 2)
    (by have := min_le_max (a := (p + 1) / 2) (b := (j + j' + 1) / 2); omega) (by omega) (by omega)
  have hsideL : ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2),
      (if s = s0 then min (padicValNat 2 (A - s0) + 1) e else
        min (1 + padicValNat 2 (ndist s s0)) (min (padicValNat 2 (A - s0) + 1) e)) ≤
      ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2), min (1 + padicValNat 2 (A - s)) e := by
    apply sum_le_sum
    intro s hs
    rw [mem_Ico] at hs
    split_ifs with h
    · rw [h, hmK]
    · exact m_ge_dist A e s s0 (by omega) (by omega) h
  have hcore : (j + j' + 1) / 2 + 1 + min (padicValNat 2 (A - s0) + 1) e +
        Psic (min (padicValNat 2 (A - s0) + 1) e) s0 +
        Psic (min (padicValNat 2 (A - s0) + 1) e) (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) +
        Psic (min (padicValNat 2 (A - s0) + 1) e) (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) + G ≤
      3 * p / 2 + j + (3 * p' / 2 + j') + Psic (min (padicValNat 2 (A - s0) + 1) e) (j / 2 - 1 - s0) +
        ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2),
          (if s = s0 then min (padicValNat 2 (A - s0) + 1) e else
            min (1 + padicValNat 2 (ndist s s0)) (min (padicValNat 2 (A - s0) + 1) e)) := by
    have hKc : min (padicValNat 2 (A - s0) + 1) e ≤ 6 * s0 + 7 := by
      by_cases hs3 : 3 ≤ s0
      · rw [← hmK]; exact hcapl s0 hs3 (by omega)
      · omega
    exact core_low_smallD_pure _ s0 p j p' j' hK1 hK8 hKc hP3s hj hp hj' hp' hjj G hG hs0 hD
  rw [hmK] at hup
  generalize min ((p + 1) / 2) ((j + j' + 1) / 2) = u at *
  generalize max ((p + 1) / 2) ((j + j' + 1) / 2) = w at *
  omega

private lemma sum_v2_succ_hj (n : ℕ) :
    ∑ t ∈ range n, padicValNat 2 (t + 1) = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    ring

private lemma psic_le_two_hj (K x : ℕ) : Psic K x ≤ 2 * x := by
  have h1 : Psic K x ≤ ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) :=
    sum_le_sum fun _ _ => min_le_left _ _
  have h2 : ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) = x + padicValNat 2 x.factorial := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, sum_v2_succ_hj]
  have h3 := sub_one_mul_padicValNat_factorial (p := 2) x
  have h4 := Nat.digit_sum_le 2 x
  omega

private lemma Fm_mono_hj (A e k l : ℕ) (h : k ≤ l) : Fm A e k ≤ Fm A e l := by
  rw [← Fs_eq_Fm, ← Fs_eq_Fm]
  unfold Fs
  exact sum_le_sum_of_subset (range_mono h)

private lemma Fm_low_le_hj (A e k : ℕ) (hk : k ≤ 2 * A + 1) : Fm A e k ≤ Psic e A := by
  have : Fm A e k ≤ Fm A e (2 * A + 1) := Fm_mono_hj A e k _ hk
  have h2 : Fm A e (2 * A + 1) = Psic e A := by
    unfold Fm; rw [if_pos le_rfl, show (2 * A + 1) / 2 = A by omega, mlow_full_eq_psic]
  omega

private lemma Fm_high_hj (A e k : ℕ) (hk : 2 * A + 2 ≤ k) :
    Fm A e k = Psic e A + e + Psic e ((k - (2 * A + 2)) / 2) := by
  unfold Fm; rw [if_neg (by omega), mlow_full_eq_psic, ghigh_eq_psic]

/-- `core_low` when `j > i*` (`u ≤ i*`): EliteDesk / next. -/
theorem core_low_highj (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ) (hG : 4 * G ≤ p + p')
    (hne : 0 < p + p') (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1)
    (hjA : 2 * A + 1 < j) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hjF := Fm_high_hj A e j (by omega)
  have hPA := psic_le_two_hj e A
  have hr'j' := Fm_mono_hj A e ((p' + 1) / 2) j' (by omega)
  have hqj : (j + j' + 1) / 2 ≤ j := by omega
  have hrj : (p + 1) / 2 ≤ j := by omega
  by_cases hq : (j + j' + 1) / 2 ≤ 2 * A + 1
  · have hFq := Fm_low_le_hj A e _ hq
    by_cases hr : (p + 1) / 2 ≤ 2 * A + 1
    · have hFr := Fm_low_le_hj A e _ hr
      omega
    · have hFr := Fm_high_hj A e ((p + 1) / 2) (by omega)
      have hm := psic_mono e (((p + 1) / 2 - (2 * A + 2)) / 2) ((j - (2 * A + 2)) / 2) (by omega)
      omega
  · have hFq := Fm_high_hj A e ((j + j' + 1) / 2) (by omega)
    have hm := psic_mono e (((j + j' + 1) / 2 - (2 * A + 2)) / 2) ((j - (2 * A + 2)) / 2) (by omega)
    have hr : (p + 1) / 2 ≤ 2 * A + 1 := by
      have := min_le_iff.mp hu
      omega
    have hFr := Fm_low_le_hj A e _ hr
    omega

/-- The rest of `core_low`: `D < o - 1` (CL4) or `j > i*`. -/
theorem core_low_rest (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ) (hG : 4 * G ≤ p + p')
    (hne : 0 < p + p') (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1)
    (hrest : ¬ (j ≤ 2 * A + 1 ∧ min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 ≤
      j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2)) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  by_cases hjA : j ≤ 2 * A + 1
  · exact core_low_smallD A e p j p' j' he1 hP3low hcapl hj hp hj' hp' hjj G hG hjA (by omega)
  · exact core_low_highj A e p j p' j' he1 he hP3low hcapl hj hp hj' hp' hjj G hG hne hu (by omega)

/-- `core_low` from CL3 and `core_low_rest` (same statement as `core_low` in Coupled.lean). -/
theorem core_low_full (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ) (hG : 4 * G ≤ p + p')
    (hne : 0 < p + p') (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  by_cases h : j ≤ 2 * A + 1 ∧ min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 ≤
      j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2
  · exact core_low_bigD A e p j p' j' he1 hP3low hcapl hj hp hj' hp' hjj G hG hne hu h.1 h.2
  · exact core_low_rest A e p j p' j' he1 he hP3low hcapl hj hp hj' hp' hjj G hG hne hu h



end KrawDev.Rlx
