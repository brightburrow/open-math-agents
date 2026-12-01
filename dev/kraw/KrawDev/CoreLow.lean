import KrawDev.Coupled
import KrawDev.Dominant
import KrawDev.Valuations

/-!
# CL. Toward `core_low` (the case `u ≤ i*` of GC1)

Notation: `o = ⌊u/2⌋`, `w' = ⌊w/2⌋`, `j'' = ⌊j/2⌋`, `m_s = min (1 + v₂ (A - s)) e`, and the capped
Legendre sum `Ψc_K x = ∑_{t=1}^{x} min (1 + v₂ t) K` (`Psic K x`).
* **CL1** `Ψc_K x = x + ∑_{1 ≤ k < K} ⌊x / 2^k⌋` (`K ≥ 1`); hence `Ψc_K` is superadditive and monotone.
* **CL2** Inside `Mlow A e o`, let `s0 < o` maximise `v₂ (A - s)`, `V = v₂ (A - s0)`,
  `K = min (V+1) e`. Then `Mlow A e o = m_{s0} + Ψc_K s0 + Ψc_K (o-1-s0)` (DI3), and for
  `s0 < a ≤ b ≤ A`, `∑_{a ≤ s < b} m_s ≥ Ψc_K (b - a)`.
* **CL3** `core_low` when `D = j'' - w' ≥ o - 1` and `j ≤ i*`: the block beats the background
  (`Ψc_K D ≥ Ψc_K (o-1)`) and the spike `m_{s0} ≤ 8 s0 + 2 ≤ 8o - 6` is paid by
  `⌊3p/2⌋ + j - q - 1 ≥ (3u - 2) + (2o - 3) - 1 ≥ 8o - 6`.
-/

namespace KrawDev

open Finset

/-- Capped Legendre sum `Ψc_K x = ∑_{t=1}^{x} min (1 + v₂ t) K`. -/
def Psic (K x : ℕ) : ℕ := ∑ t ∈ range x, min (1 + padicValNat 2 (t + 1)) K

private lemma min_cap_eq (K n : ℕ) (hK : 1 ≤ K) (hn : n ≠ 0) :
    min (1 + padicValNat 2 n) K = 1 + ∑ k ∈ Ico 1 K, (if 2 ^ k ∣ n then 1 else 0) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [sum_Ico_succ_top hK, ← add_assoc, ← ih]
    by_cases h : 2 ^ K ∣ n
    · have := (padicValNat_dvd_iff_le hn).1 h
      rw [if_pos h, min_eq_right (by omega), min_eq_right (by omega)]
    · have : ¬ K ≤ padicValNat 2 n := fun hle => h ((padicValNat_dvd_iff_le hn).2 hle)
      rw [if_neg h, min_eq_left (by omega), min_eq_left (by omega), add_zero]

/-- **CL1** Capped Legendre formula. -/
theorem psic_formula (K x : ℕ) (hK : 1 ≤ K) :
    Psic K x = x + ∑ k ∈ Ico 1 K, x / 2 ^ k := by
  induction x with
  | zero => simp [Psic]
  | succ x ih =>
    unfold Psic at ih ⊢
    rw [sum_range_succ, ih, min_cap_eq K (x + 1) hK (by omega)]
    have : ∑ k ∈ Ico 1 K, (x + 1) / 2 ^ k =
        ∑ k ∈ Ico 1 K, (x / 2 ^ k + if 2 ^ k ∣ x + 1 then 1 else 0) :=
      sum_congr rfl fun k _ => Nat.succ_div
    rw [this, sum_add_distrib]
    ring

/-- **CL1** Superadditivity. -/
theorem psic_superadd (K a b : ℕ) (hK : 1 ≤ K) : Psic K a + Psic K b ≤ Psic K (a + b) := by
  rw [psic_formula K a hK, psic_formula K b hK, psic_formula K (a + b) hK]
  have := sum_le_sum (s := Ico 1 K) fun k _ => Nat.div_add_div_le_add_div (x := a) (y := b) (z := 2 ^ k)
  rw [sum_add_distrib] at this
  omega

/-- **CL1** Monotonicity. -/
theorem psic_mono (K a b : ℕ) (hab : a ≤ b) : Psic K a ≤ Psic K b :=
  sum_le_sum_of_subset (range_mono hab)

/-- The full background below `i*` is a capped Legendre sum: `Mlow A e A = Ψc_e A`
(reindex `t = A - s`). -/
theorem mlow_full_eq_psic (A e : ℕ) : Mlow A e A = Psic e A := by
  unfold Mlow Psic
  rw [← sum_range_reflect (fun t => min (1 + padicValNat 2 (t + 1)) e) A]
  apply sum_congr rfl
  intro s hs
  rw [mem_range] at hs
  show min (1 + padicValNat 2 (A - s)) e = min (1 + padicValNat 2 (A - 1 - s + 1)) e
  rw [show A - 1 - s + 1 = A - s by omega]

/-- `Ghigh e B = Ψc_e B` (by definition). -/
theorem ghigh_eq_psic (e B : ℕ) : Ghigh e B = Psic e B := rfl

private lemma min_shuffle (a V e : ℕ) : min (1 + min a V) e = min (1 + a) (min (V + 1) e) := by
  simp only [min_def]
  split_ifs <;> omega

private lemma min_le_aux (x V y e : ℕ) (h : min x V ≤ y) :
    min (1 + x) (min (V + 1) e) ≤ min (1 + y) e := by
  simp only [min_def] at *
  split_ifs at * <;> omega

/-- **CL2** (upper, in fact exact) The local dominant `s0` of `[0, o)` pins every other term. -/
theorem mlow_upper (A e o s0 : ℕ) (ho : o ≤ A) (hs0 : s0 < o)
    (hmax : ∀ s, s < o → padicValNat 2 (A - s) ≤ padicValNat 2 (A - s0)) :
    Mlow A e o = min (1 + padicValNat 2 (A - s0)) e +
      Psic (min (padicValNat 2 (A - s0) + 1) e) s0 +
      Psic (min (padicValNat 2 (A - s0) + 1) e) (o - 1 - s0) := by
  have hterm : ∀ s, s < o → s ≠ s0 →
      min (1 + padicValNat 2 (A - s)) e =
        min (1 + padicValNat 2 (if s ≤ s0 then s0 - s else s - s0))
          (min (padicValNat 2 (A - s0) + 1) e) := by
    intro s hs hne
    rw [(dominant_exact A s s0 (by omega) (by omega) hne (hmax s hs)).1]
    exact min_shuffle _ _ _
  unfold Mlow
  rw [← sum_range_add_sum_Ico _ (show s0 + 1 ≤ o by omega), sum_range_succ]
  have hlow : ∑ s ∈ range s0, min (1 + padicValNat 2 (A - s)) e =
      Psic (min (padicValNat 2 (A - s0) + 1) e) s0 := by
    unfold Psic
    rw [← sum_range_reflect
      (fun t => min (1 + padicValNat 2 (t + 1)) (min (padicValNat 2 (A - s0) + 1) e)) s0]
    apply sum_congr rfl
    intro s hs
    rw [mem_range] at hs
    show min (1 + padicValNat 2 (A - s)) e =
      min (1 + padicValNat 2 (s0 - 1 - s + 1)) (min (padicValNat 2 (A - s0) + 1) e)
    rw [hterm s (by omega) (by omega), if_pos (by omega), show s0 - 1 - s + 1 = s0 - s by omega]
  have hhigh : ∑ s ∈ Ico (s0 + 1) o, min (1 + padicValNat 2 (A - s)) e =
      Psic (min (padicValNat 2 (A - s0) + 1) e) (o - 1 - s0) := by
    unfold Psic
    rw [sum_Ico_eq_sum_range, show o - (s0 + 1) = o - 1 - s0 by omega]
    apply sum_congr rfl
    intro t ht
    rw [mem_range] at ht
    show min (1 + padicValNat 2 (A - (s0 + 1 + t))) e =
      min (1 + padicValNat 2 (t + 1)) (min (padicValNat 2 (A - s0) + 1) e)
    rw [hterm (s0 + 1 + t) (by omega) (by omega), if_neg (by omega),
      show s0 + 1 + t - s0 = t + 1 by omega]
  rw [hlow, hhigh]
  ring

/-- **CL2** (lower) A block above the local dominant carries at least `Ψc_K` of its length. -/
theorem mlow_block_lower (A e s0 a b : ℕ) (he1 : 1 ≤ e) (hsa : s0 < a) (hab : a ≤ b)
    (hbA : b ≤ A) :
    Psic (min (padicValNat 2 (A - s0) + 1) e) (b - a) ≤
      ∑ s ∈ Ico a b, min (1 + padicValNat 2 (A - s)) e := by
  set K := min (padicValNat 2 (A - s0) + 1) e with hK
  have hK1 : 1 ≤ K := le_min (by omega) he1
  have hterm : ∀ s, a ≤ s → s < b → min (1 + padicValNat 2 (s - s0)) K ≤
      min (1 + padicValNat 2 (A - s)) e := by
    intro s h1 h2
    have h3 : 2 ^ min (padicValNat 2 (s - s0)) (padicValNat 2 (A - s0)) ∣ A - s0 :=
      (pow_dvd_pow 2 (min_le_right _ _)).trans pow_padicValNat_dvd
    have h4 : 2 ^ min (padicValNat 2 (s - s0)) (padicValNat 2 (A - s0)) ∣ s - s0 :=
      (pow_dvd_pow 2 (min_le_left _ _)).trans pow_padicValNat_dvd
    have hd : 2 ^ min (padicValNat 2 (s - s0)) (padicValNat 2 (A - s0)) ∣ A - s := by
      rw [show A - s = (A - s0) - (s - s0) by omega]
      exact Nat.dvd_sub h3 h4
    have hle := (padicValNat_dvd_iff_le (by omega)).1 hd
    rw [hK]
    exact min_le_aux _ _ _ _ hle
  have hsplit : Psic K (a - s0 - 1 + (b - a)) = Psic K (a - s0 - 1) +
      ∑ t ∈ range (b - a), min (1 + padicValNat 2 (a - s0 - 1 + t + 1)) K := by
    unfold Psic
    rw [sum_range_add]
  have hsum : ∑ t ∈ range (b - a), min (1 + padicValNat 2 (a - s0 - 1 + t + 1)) K ≤
      ∑ s ∈ Ico a b, min (1 + padicValNat 2 (A - s)) e := by
    rw [sum_Ico_eq_sum_range]
    apply sum_le_sum
    intro t ht
    rw [mem_range] at ht
    rw [show a - s0 - 1 + t + 1 = a + t - s0 by omega]
    exact hterm (a + t) (by omega) (by omega)
  have hsup := psic_superadd K (a - s0 - 1) (b - a) hK1
  omega

private lemma Fm_low (A e k : ℕ) (hk : k ≤ 2 * A + 1) : Fm A e k = Mlow A e (k / 2) := by
  unfold Fm
  rw [if_pos hk]

private lemma Mlow_mono (A e x y : ℕ) (h : x ≤ y) : Mlow A e x ≤ Mlow A e y :=
  sum_le_sum_of_subset (range_mono h)

/-- **CL3** `core_low` when the block is at least as long as the background
(`D = ⌊j/2⌋ - ⌊w/2⌋ ≥ o - 1`) and `j ≤ i*`. -/
theorem core_low_bigD (A e p j p' j' : ℕ) (he1 : 1 ≤ e)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hne : 0 < p + p') (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1)
    (hjA : j ≤ 2 * A + 1)
    (hD : min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 ≤
      j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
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
    omega

/-- Valuations relative to any index `s0`: `m_s ≥ min (1 + v₂ |s - s0|) K`, `K = min (v₂ (A - s0) + 1) e`
(no maximality needed: `2^min` divides both `A - s0` and `|s - s0|`). -/
theorem m_ge_dist (A e s s0 : ℕ) (hs : s < A) (hs0 : s0 < A) (hne : s ≠ s0) :
    min (1 + padicValNat 2 (ndist s s0)) (min (padicValNat 2 (A - s0) + 1) e) ≤
      min (1 + padicValNat 2 (A - s)) e := by
  have h3 : 2 ^ min (padicValNat 2 (ndist s s0)) (padicValNat 2 (A - s0)) ∣ A - s0 :=
    (pow_dvd_pow 2 (min_le_right _ _)).trans pow_padicValNat_dvd
  have h4 : 2 ^ min (padicValNat 2 (ndist s s0)) (padicValNat 2 (A - s0)) ∣ ndist s s0 :=
    (pow_dvd_pow 2 (min_le_left _ _)).trans pow_padicValNat_dvd
  have hd : 2 ^ min (padicValNat 2 (ndist s s0)) (padicValNat 2 (A - s0)) ∣ A - s := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hn : ndist s s0 = s0 - s := by unfold ndist; rw [if_pos (by omega)]
      rw [hn] at h3 h4 ⊢
      rw [show A - s = (A - s0) + (s0 - s) by omega]; exact dvd_add h3 h4
    · have hn : ndist s s0 = s - s0 := by unfold ndist; rw [if_neg (by omega)]
      rw [hn] at h3 h4 ⊢
      rw [show A - s = (A - s0) - (s - s0) by omega]; exact Nat.dvd_sub h3 h4
  exact min_le_aux _ _ _ _ ((padicValNat_dvd_iff_le (by omega)).1 hd)

/-- The block above `s0` in exact Legendre form: `Ψc_K (b-1-s0) ≤ Ψc_K (a-1-s0) + ∑_{a ≤ s < b} m_s`. -/
theorem block_lower_exact (A e s0 a b : ℕ) (hsa : s0 < a) (hab : a ≤ b) (hbA : b ≤ A) :
    Psic (min (padicValNat 2 (A - s0) + 1) e) (b - 1 - s0) ≤
      Psic (min (padicValNat 2 (A - s0) + 1) e) (a - 1 - s0) +
        ∑ s ∈ Ico a b, min (1 + padicValNat 2 (A - s)) e := by
  set K := min (padicValNat 2 (A - s0) + 1) e with hK
  have hsplit : Psic K (a - s0 - 1 + (b - a)) = Psic K (a - s0 - 1) +
      ∑ t ∈ range (b - a), min (1 + padicValNat 2 (a - s0 - 1 + t + 1)) K := by
    unfold Psic
    rw [sum_range_add]
  have hsum : ∑ t ∈ range (b - a), min (1 + padicValNat 2 (a - s0 - 1 + t + 1)) K ≤
      ∑ s ∈ Ico a b, min (1 + padicValNat 2 (A - s)) e := by
    rw [sum_Ico_eq_sum_range]
    apply sum_le_sum
    intro t ht
    rw [mem_range] at ht
    have h := m_ge_dist A e (a + t) s0 (by omega) (by omega) (by omega)
    unfold ndist at h
    rw [if_neg (by omega)] at h
    rw [show a - s0 - 1 + t + 1 = a + t - s0 by omega]
    exact h
  rw [show a - s0 - 1 + (b - a) = b - 1 - s0 by omega, show a - s0 - 1 = a - 1 - s0 by omega]
    at hsplit
  rw [show a - s0 - 1 = a - 1 - s0 by omega] at hsum
  omega

private lemma sum_v_succ_cl (n : ℕ) :
    ∑ t ∈ range n, padicValNat 2 (t + 1) = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    ring

private lemma psic_le_two_cl (K x : ℕ) : Psic K x ≤ 2 * x := by
  have h1 : Psic K x ≤ ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) :=
    sum_le_sum fun _ _ => min_le_left _ _
  have h2 : ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) = x + padicValNat 2 x.factorial := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, sum_v_succ_cl]
  have h3 := padicValNat_two_factorial x
  omega

/-- **CL4 (pure core, `D < o - 1`)**: everything relative to the local dominant `s0` of `[0, o)`,
with `K = m_{s0} = min (1 + v₂ (A - s0)) e`. Checked in C (`dev/kraw/scans`): full search `j ≤ 200`
(all `s0 < o`, `K ≤ 8 s0 + 2`), targeted `j` near `1024, 2048, 4096, 8192` (`s0 ≥ o - 3`,
`K ≥ 8 s0 - 6`, `j' ≤ 12`): min slack `2` (e.g. `p = 2055, j = 2048, p' = j' = 7, s0 = 513,
K = 4106`). Both the P3 constraint below `s0` and the exact `j'`-side are needed: without them it
fails at `s0 = 32, K = 258` and at `s0 = 257, K = 2058, j' = 4`. **It is false with only `K ≤ 8 s0 + 2`** (local dominant at the P3 cap plus a
secondary spike: `s0 = 2 + 2^17`, `K = 8 s0 + 2` gives `-3`); under the cap `K ≤ 6 s0 + 4` the slack
is `≥ 2 s0 - 2` (`dev/kraw/scans/cl4_big.py`). -/
theorem core_low_smallD_pure (K s0 p j p' j' : ℕ) (hK1 : 1 ≤ K) (hK : K ≤ 8 * s0 + 2)
    (hKc : K ≤ 6 * s0 + 4)
    (hP3s : ∀ s, s < s0 → min (1 + padicValNat 2 (s0 - s)) K ≤ 8 * s + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hs0 : s0 < min ((p + 1) / 2) ((j + j' + 1) / 2) / 2)
    (hD : j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 <
      min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1) :
    (j + j' + 1) / 2 + 1 + K + Psic K s0 +
        Psic K (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) +
        Psic K (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) ≤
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
  have hA := psic_le_two_cl K s0
  have hB := psic_le_two_cl K (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0)
  have hmono := psic_mono K (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0)
    (j / 2 - 1 - s0) (by omega)
  generalize min ((p + 1) / 2) ((j + j' + 1) / 2) = u at *
  generalize max ((p + 1) / 2) ((j + j' + 1) / 2) = w at *
  omega

/-- **CL4s** (`s0 ≤ 2`, no cap): CL4 when the local dominant is one of the first three odd indices
(`i = 1, 3, 5`), with only `K ≤ 8 s0 + 2`. Needed for `hcap7` (Cap only for `i ≥ 7`). Mac measured min
slack 4 (`j < 700`). -/
theorem core_low_smallD_pure_s2 (K s0 p j p' j' : ℕ) (hK1 : 1 ≤ K) (hK : K ≤ 8 * s0 + 2)
    (hs2 : s0 ≤ 2)
    (hP3s : ∀ s, s < s0 → min (1 + padicValNat 2 (s0 - s)) K ≤ 8 * s + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hs0 : s0 < min ((p + 1) / 2) ((j + j' + 1) / 2) / 2)
    (hD : j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 <
      min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1) :
    (j + j' + 1) / 2 + 1 + K + Psic K s0 +
        Psic K (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) +
        Psic K (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) ≤
      3 * p / 2 + j + (3 * p' / 2 + j') + Psic K (j / 2 - 1 - s0) +
        ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2),
          (if s = s0 then K else min (1 + padicValNat 2 (ndist s s0)) K) := by
  by_cases h6 : K ≤ 6 * s0 + 4
  · exact core_low_smallD_pure K s0 p j p' j' hK1 hK h6 hP3s hj hp hj' hp' hjj hs0 hD
  · -- only `s0 = 2`, `K ∈ {17, 18}` is left
    have hs : s0 = 2 := by omega
    subst hs
    have hqj : (j + j' + 1) / 2 ≤ j := by omega
    have hrj : (p + 1) / 2 ≤ j := by omega
    have hwj : max ((p + 1) / 2) ((j + j' + 1) / 2) ≤ j := max_le hrj hqj
    have hur := min_le_left ((p + 1) / 2) ((j + j' + 1) / 2)
    have huq := min_le_right ((p + 1) / 2) ((j + j' + 1) / 2)
    have hqw := le_max_right ((p + 1) / 2) ((j + j' + 1) / 2)
    have hrw := le_max_left ((p + 1) / 2) ((j + j' + 1) / 2)
    have huw := min_le_max (a := (p + 1) / 2) (b := (j + j' + 1) / 2)
    -- `Ψc_K 2 = min 1 K + min 2 K ≤ 3`
    have hA : Psic K 2 ≤ 3 := by
      have h1 : padicValNat 2 1 = 0 := padicValNat_one_right 2
      have h2 : padicValNat 2 2 = 1 := padicValNat.self (by norm_num)
      unfold Psic
      rw [sum_range_succ, sum_range_one]
      simp only [zero_add, show (1 : ℕ) + 1 = 2 by rfl, h1, h2]
      have := min_le_left (1 + 0) K
      have := min_le_left (1 + 1) K
      omega
    have hB := psic_le_two_cl K (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - 2)
    -- the block: `Ψc (j''-3) ≥ Ψc (w'-3) + (j'' - w')`
    have hsup := psic_superadd K (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - 2)
      (j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) hK1
    rw [show max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - 2 +
        (j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) = j / 2 - 1 - 2 by omega] at hsup
    have hDx : j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 ≤
        Psic K (j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) := by
      rw [psic_formula K _ hK1]
      omega
    rcases le_total ((p + 1) / 2) ((j + j' + 1) / 2) with h | h
    · rw [min_eq_left h, max_eq_right h] at *
      generalize hR : (p + 1) / 2 = R at *
      generalize hQ : (j + j' + 1) / 2 = Q at *
      omega
    · rw [min_eq_right h, max_eq_left h] at *
      generalize hR : (p + 1) / 2 = R at *
      generalize hQ : (j + j' + 1) / 2 = Q at *
      omega

/-- `core_low` when `j ≤ i*` and `D < o - 1`, from CL4. -/
theorem core_low_smallD (A e p j p' j' : ℕ) (he1 : 1 ≤ e)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 4)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hjA : j ≤ 2 * A + 1)
    (hD : j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 <
      min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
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
        Psic (min (padicValNat 2 (A - s0) + 1) e) (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) ≤
      3 * p / 2 + j + (3 * p' / 2 + j') + Psic (min (padicValNat 2 (A - s0) + 1) e) (j / 2 - 1 - s0) +
        ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2),
          (if s = s0 then min (padicValNat 2 (A - s0) + 1) e else
            min (1 + padicValNat 2 (ndist s s0)) (min (padicValNat 2 (A - s0) + 1) e)) := by
    by_cases hs3 : 3 ≤ s0
    · have hKc : min (padicValNat 2 (A - s0) + 1) e ≤ 6 * s0 + 4 := by
        rw [← hmK]; exact hcapl s0 hs3 (by omega)
      exact core_low_smallD_pure _ s0 p j p' j' hK1 hK8 hKc hP3s hj hp hj' hp' hjj hs0 hD
    · exact core_low_smallD_pure_s2 _ s0 p j p' j' hK1 hK8 (by omega) hP3s hj hp hj' hp' hjj hs0 hD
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

private lemma Fm_low_le_hj (A e k : ℕ) (hk : k ≤ 2 * A + 1) : Fm A e k ≤ 2 * A := by
  have : Fm A e k ≤ Fm A e (2 * A + 1) := Fm_mono_hj A e k _ hk
  have h2 : Fm A e (2 * A + 1) = Psic e A := by
    unfold Fm; rw [if_pos le_rfl, show (2 * A + 1) / 2 = A by omega, mlow_full_eq_psic]
  have := psic_le_two_hj e A
  omega

private lemma Fm_high_hj (A e k : ℕ) (hk : 2 * A + 2 ≤ k) :
    Fm A e k = Psic e A + e + Psic e ((k - (2 * A + 2)) / 2) := by
  unfold Fm; rw [if_neg (by omega), mlow_full_eq_psic, ghigh_eq_psic]

/-- `core_low` when `j > i*` (`u ≤ i*`): EliteDesk / next. -/
theorem core_low_highj (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 4)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hne : 0 < p + p') (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1)
    (hjA : 2 * A + 1 < j) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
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
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 4)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hne : 0 < p + p') (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1)
    (hrest : ¬ (j ≤ 2 * A + 1 ∧ min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 ≤
      j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2)) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  by_cases hjA : j ≤ 2 * A + 1
  · exact core_low_smallD A e p j p' j' he1 hP3low hcapl hj hp hj' hp' hjj hjA (by omega)
  · exact core_low_highj A e p j p' j' he1 he hP3low hcapl hj hp hj' hp' hjj hne hu (by omega)

/-- `core_low` from CL3 and `core_low_rest` (same statement as `core_low` in Coupled.lean). -/
theorem core_low_full (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 4)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hne : 0 < p + p') (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  by_cases h : j ≤ 2 * A + 1 ∧ min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 ≤
      j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2
  · exact core_low_bigD A e p j p' j' he1 hP3low hj hp hj' hp' hjj hne hu h.1 h.2
  · exact core_low_rest A e p j p' j' he1 he hP3low hcapl hj hp hj' hp' hjj hne hu h

end KrawDev
