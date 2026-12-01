import KrawDev.Gen

/-!
# GC. Coupled margin inequality (restated GP3)

After DI1–DI3 (Dominant.lean), on a window `[0, K)` with dominant odd index `i* = 2A+1` and
`e = v₂(m - i*) ≤ 4 i* - 2 = 8A + 2` (P3), the valuations are exactly
`a i = if i = i* then e else if i odd then min (v₂ |i - i*|) e else 0`.
`Fs A e k = ∑_{i<k} a i`. GC1 is the margin inequality for this explicit sequence.
Checked exhaustively in C for all windows `K ≤ 2000` (dev/kraw/scans/coupled.c): min slack 0
(i.e. `E = 1`) only at the trivial corner; `E ≥ 3` whenever the dominant index is inside.
-/

namespace KrawDev

open Finset

/-- distance on ℕ -/
def ndist (i k : ℕ) : ℕ := if i ≤ k then k - i else i - k

/-- The induced valuation sequence. -/
def aseq (A e i : ℕ) : ℕ :=
  if i = 2 * A + 1 then e else if i % 2 = 1 then min (padicValNat 2 (ndist i (2 * A + 1))) e else 0

/-- Partial sums. -/
def Fs (A e k : ℕ) : ℕ := ∑ i ∈ range k, aseq A e i

/-! ## GC1 as an exact model inequality

The sequence `aseq A e` has an explicit prefix sum (proved below, `Fs_eq_Fm`):
* below `i* = 2A+1`: `Fs k = Mlow A e (k/2)`, `Mlow A e x = ∑_{s<x} min (1 + v₂ (A - s)) e`
  (the odd index `2s+1` sits at distance `2(A-s)` from `i*`);
* above: `Fs k = Mlow A e A + e + Ghigh e (B k)`, `B k = (k - (2A+2)) / 2` (odd indices strictly
  between `i*` and `k`), `Ghigh e B = ∑_{t<B} min (1 + v₂ (t+1)) e`.
P3 is exactly `min (1 + v₂ (A - s)) e ≤ 8s + 2` for `s < A` together with `e ≤ 8A + 2` (above `i*`
every term is `≤ e < 4i - 2`). So GC1 is equivalent to `coupled_margin_model`, an inequality in
`Mlow`, `Ghigh`, `e` only, split into three cases by the coefficient of `e`.

Rule (from two false over-approximations): every block on the right (`Fm j - Fm w`,
`Fm j' - Fm r'`) must stay an exact model sum; a plain count fails
(`core_low`-type: `A = s0 + 2^(8 s0 + 1)`, `s0 = 11`, `p = j = 47`; `j'`-side:
`A = 257, e = 2058, p = 1031, j = 1027, j' = 4`), and replacing `Mlow A e A` by `Ψ A` fails at
`A = 128` (P3 below `i*` is essential). Only left-hand terms may be over-approximated.
Tight (equality-type) families of the `u > i*` case: `p = j = 2u - 1`, `j' = 0`, `e = 8A + 2`,
`u = i* + 1` (the block and the background cancel; the margin is `⌊3p/2⌋ + j - q - e`).
-/

/-- `∑_{s<x} min (1 + v₂ (A - s)) e`: valuations at the odd indices `2s+1 < 2x` below `i*`. -/
def Mlow (A e x : ℕ) : ℕ := ∑ s ∈ range x, min (1 + padicValNat 2 (A - s)) e

/-- `∑_{t<B} min (1 + v₂ (t+1)) e`: valuations at the first `B` odd indices above `i*`. -/
def Ghigh (e B : ℕ) : ℕ := ∑ t ∈ range B, min (1 + padicValNat 2 (t + 1)) e

/-- The explicit prefix sum of `aseq A e`. -/
def Fm (A e k : ℕ) : ℕ :=
  if k ≤ 2 * A + 1 then Mlow A e (k / 2) else Mlow A e A + e + Ghigh e ((k - (2 * A + 2)) / 2)

private lemma aseq_even (A e i : ℕ) (h : i % 2 = 0) : aseq A e i = 0 := by
  unfold aseq
  split_ifs <;> omega

private lemma Fs_succ (A e k : ℕ) : Fs A e (k + 1) = Fs A e k + aseq A e k := by
  unfold Fs; rw [sum_range_succ]

private lemma sum_range_odd (g : ℕ → ℕ) (hg : ∀ i, i % 2 = 0 → g i = 0) (u : ℕ) :
    ∑ i ∈ range u, g i = ∑ s ∈ range (u / 2), g (2 * s + 1) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one u with h | h
    · rw [hg u h, add_zero, show (u + 1) / 2 = u / 2 by omega]
    · rw [show (u + 1) / 2 = u / 2 + 1 by omega, sum_range_succ,
        show 2 * (u / 2) + 1 = u by omega]

theorem aseq_low (A e s : ℕ) (hs : s < A) :
    aseq A e (2 * s + 1) = min (1 + padicValNat 2 (A - s)) e := by
  unfold aseq
  rw [if_neg (by omega), if_pos (by omega)]
  have hd : ndist (2 * s + 1) (2 * A + 1) = 2 * (A - s) := by
    unfold ndist; rw [if_pos (by omega)]; omega
  rw [hd, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]

/-- Below `i*` exactly: `Fs u = ∑_{s < u/2} min (1 + v₂ (A - s)) e`. -/
private lemma Fs_low_exact (A e u : ℕ) (hu : u ≤ 2 * A + 1) :
    Fs A e u = ∑ s ∈ range (u / 2), min (1 + padicValNat 2 (A - s)) e := by
  unfold Fs
  rw [sum_range_odd (aseq A e) (fun i h => aseq_even A e i h) u]
  exact sum_congr rfl fun s hs => aseq_low A e s (by rw [mem_range] at hs; omega)

/-- Above `i*`: `Fs k = Fs (2A+1) + e + ∑_{t < B k} min (1 + v₂ (t+1)) e`. -/
private lemma Fs_high (A e k : ℕ) (hk : 2 * A + 2 ≤ k) :
    Fs A e k = Fs A e (2 * A + 1) + e +
      ∑ t ∈ range ((k - (2 * A + 2)) / 2), min (1 + padicValNat 2 (t + 1)) e := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : Fs A e (2 * A + 2) = Fs A e (2 * A + 1) + aseq A e (2 * A + 1) :=
      Fs_succ A e (2 * A + 1)
    have h2 : aseq A e (2 * A + 1) = e := by simp [aseq]
    rw [h1, h2, Nat.sub_self, Nat.zero_div, range_zero, sum_empty, add_zero]
  | succ k hk ih =>
    rw [Fs_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [aseq_even A e k h, show (k + 1 - (2 * A + 2)) / 2 = (k - (2 * A + 2)) / 2 by omega]
      ring
    · rw [show (k + 1 - (2 * A + 2)) / 2 = (k - (2 * A + 2)) / 2 + 1 by omega, sum_range_succ]
      have : aseq A e k = min (1 + padicValNat 2 ((k - (2 * A + 2)) / 2 + 1)) e := by
        unfold aseq
        rw [if_neg (by omega), if_pos h]
        have hd : ndist k (2 * A + 1) = 2 * ((k - (2 * A + 2)) / 2 + 1) := by
          unfold ndist; rw [if_neg (by omega)]; omega
        rw [hd, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
      rw [this]
      ring

/-- The prefix sums of `aseq` are the explicit model. -/
theorem Fs_eq_Fm (A e k : ℕ) : Fs A e k = Fm A e k := by
  unfold Fm Mlow Ghigh
  split_ifs with hk
  · exact Fs_low_exact A e k hk
  · rw [Fs_high A e k (by omega), Fs_low_exact A e (2 * A + 1) le_rfl,
      show (2 * A + 1) / 2 = A by omega]

/-! The original GC1 (`coupled_margin`, P3 only) was false (dev/kraw/scans/GC1_counterexample.md)
and has been removed with its three case cores; see `coupled_margin_cap` in CoupledFinal.lean. -/

end KrawDev
