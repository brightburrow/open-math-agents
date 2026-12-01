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

/-! ## Reduction of GC1 to two pure cores

Write `r = ⌈p/2⌉`, `r' = ⌈p'/2⌉`, `q = ⌈(j+j')/2⌉`, `u = min r q`, `w = max r q` (WLOG `j' ≤ j`).
Since `Fs q + Fs r = Fs u + Fs w`, GC1 is `Fs u + q + 1 ≤ ⌊3p/2⌋ + j + ⌊3p'/2⌋ + j' + (Fs j - Fs w)
+ (Fs j' - Fs r')`. Two safe simplifications (checked in C, `dev/kraw/scans`):
(a) `Fs j' - Fs r' ≥ ⌊j'/2⌋ - ⌊r'/2⌋` (each odd index carries `≥ 1`), and
(b) background above `i*` inside `u` is bounded by `Ψ` (no `e`-cap needed there).
The block `Fs j - Fs w` must keep its factorial structure when `u > i*` (a plain count fails, e.g.
`A = 14, e = 114, p = j = 59, p' = j' = 0`). This leaves one pure inequality per case:
* `core_low` (`u ≤ i* = 2A+1`, the coefficient of `e` is `≥ 0`): `e` disappears entirely;
* `core_high_lo` / `core_high_hi` (`u ≥ 2A+2`, coefficient `-1` or `0`), split on `j' ≤ i*`: with
  `B k = (k - (2A+2)) / 2` (odd indices strictly between `i*` and `k`),
  `Fs k = Fs (2A+1) + e + ∑_{t < B k} min (1 + v₂ (t+1)) e` and `Fs (2A+1) = ∑_{s<A} min (1 + v₂ (A-s)) e`
  exactly (P3 below `i*` is needed: with `Ψ A` in its place the core fails at `A = 128`).
-/

/-- `Ψ x = x + v₂ (x!) = ∑_{t=1}^{x} (1 + v₂ t)`. -/
def Psi (x : ℕ) : ℕ := x + padicValNat 2 x.factorial

/-- **GC-low** Core for `u ≤ i*` (`e`-free). In the parametrisation of the paper,
`u / 2` is the number of odd indices below `u`, all below `i* = 2A+1`; `min (1 + v₂ (A - s)) (8s+2)`
is `v₂ |(2s+1) - i*|` capped by P3. -/
theorem core_low (A p j p' j' : ℕ) (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p')
    (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (hne : 0 < p + p')
    (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1) :
    ∑ s ∈ range (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2),
        min (1 + padicValNat 2 (A - s)) (8 * s + 2) + (j + j' + 1) / 2 + 1 ≤
      3 * p / 2 + j + (3 * p' / 2 + j') +
        (j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) + (j' / 2 - (p' + 1) / 2 / 2) := by
  sorry

/-- **GC-high-lo** Core for `u > i*` (the `c = -1` case) with `j' ≤ i*`. Notation:
`m_s = min (1 + v₂ (A - s)) e` is the valuation at the odd index `2s+1 < i* = 2A+1` (so
`Fs (2A+1) = ∑_{s<A} m_s`, and P3 below `i*` reads `m_s ≤ 8s+2`); `B k = (k - (2A+2)) / 2` counts the
odd indices strictly between `i*` and `k`, i.e. `r = 2A+2+2Br+ρ`, `q = 2A+2+2Bq+κ`, `j = 2A+2+2Bj+ι`
(`ρ, κ, ι < 2`), `Bu = min Br Bq`, `Bw = max Br Bq`. The block `Fs j - Fs w = ∑_{Bw ≤ t < Bj}
min (1 + v₂ (t+1)) e` keeps its factorial structure; the `j'`-side is exact:
`Fs j' - Fs r' = ∑_{⌊r'/2⌋ ≤ s < ⌊j'/2⌋} m_s` (a plain count fails, e.g. `A = 257`, `e = 2058`,
`p = 1031`, `j = 1027`, `j' = 4`, where `m_1 = 9`). Background above `i*` inside `u` is `≤ Ψ Bu`.
Tight (equality-type) families: `p = j = 2u - 1`, `j' = 0`, `e = 8A + 2 = 4 i* - 2`, `u = i* + 1`
(there the block and the background cancel and the margin is `⌊3p/2⌋ + j - q - e`). -/
theorem core_high_lo (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hj'A : j' ≤ 2 * A + 1) (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) :
    e + ∑ s ∈ range A, min (1 + padicValNat 2 (A - s)) e +
        Psi ((min ((p + 1) / 2) ((j + j' + 1) / 2) - (2 * A + 2)) / 2) + (j + j' + 1) / 2 + 1 ≤
      3 * p / 2 + j + (3 * p' / 2 + j') +
        ∑ t ∈ Ico ((max ((p + 1) / 2) ((j + j' + 1) / 2) - (2 * A + 2)) / 2)
            ((j - (2 * A + 2)) / 2), min (1 + padicValNat 2 (t + 1)) e +
        ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2), min (1 + padicValNat 2 (A - s)) e := by
  sorry

/-- **GC-high-hi** Core for `u > i*` with `j' > i*` (notation as in `core_high_lo`). The `j'`-side
is bounded by the count of odd indices in `[r', j')`, plus `e - 1` when `i*` lies in it. -/
theorem core_high_hi (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hj'A : 2 * A + 2 ≤ j') (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) :
    e + ∑ s ∈ range A, min (1 + padicValNat 2 (A - s)) e +
        Psi ((min ((p + 1) / 2) ((j + j' + 1) / 2) - (2 * A + 2)) / 2) + (j + j' + 1) / 2 + 1 ≤
      3 * p / 2 + j + (3 * p' / 2 + j') +
        ∑ t ∈ Ico ((max ((p + 1) / 2) ((j + j' + 1) / 2) - (2 * A + 2)) / 2)
            ((j - (2 * A + 2)) / 2), min (1 + padicValNat 2 (t + 1)) e +
        (j' / 2 - (p' + 1) / 2 / 2) + (if (p' + 1) / 2 ≤ 2 * A + 1 then e - 1 else 0) := by
  sorry

private lemma sum_v_succ_c (n : ℕ) :
    ∑ t ∈ range n, padicValNat 2 (t + 1) = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    ring

private lemma sum_one_add_v (n : ℕ) : ∑ t ∈ range n, (1 + padicValNat 2 (t + 1)) = Psi n := by
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, sum_v_succ_c]
  rfl

private lemma G_le_psi (e B : ℕ) : ∑ t ∈ range B, min (1 + padicValNat 2 (t + 1)) e ≤ Psi B :=
  (sum_le_sum fun _ _ => min_le_left _ _).trans (sum_one_add_v B).le

private lemma aseq_even (A e i : ℕ) (h : i % 2 = 0) : aseq A e i = 0 := by
  unfold aseq
  split_ifs <;> omega

private lemma aseq_odd_pos (A e i : ℕ) (he1 : 1 ≤ e) (h : i % 2 = 1) : 1 ≤ aseq A e i := by
  unfold aseq
  split_ifs with h1
  · exact he1
  · apply le_min _ he1
    apply one_le_padicValNat_of_dvd
    · unfold ndist; split_ifs <;> omega
    · unfold ndist; split_ifs <;> omega

private lemma Fs_succ (A e k : ℕ) : Fs A e (k + 1) = Fs A e k + aseq A e k := by
  unfold Fs; rw [sum_range_succ]

/-- (a) Each odd index carries at least `1`. -/
private lemma Fs_count (A e x y : ℕ) (he1 : 1 ≤ e) (hxy : x ≤ y) :
    Fs A e x + (y / 2 - x / 2) ≤ Fs A e y := by
  induction y, hxy using Nat.le_induction with
  | base => simp
  | succ y hxy ih =>
    rw [Fs_succ]
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · have : (y + 1) / 2 = y / 2 := by omega
      omega
    · have := aseq_odd_pos A e y he1 h
      have : (y + 1) / 2 = y / 2 + 1 := by omega
      omega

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

/-- (b) Below `i*`: `Fs u ≤ ∑_{s < u/2} min (1 + v₂ (A - s)) (8s+2)` (no `e`-cap needed). -/
private lemma Fs_low (A e u : ℕ) (hP3 : ∀ i, 1 ≤ i → aseq A e i ≤ 4 * i - 2)
    (hu : u ≤ 2 * A + 1) :
    Fs A e u ≤ ∑ s ∈ range (u / 2), min (1 + padicValNat 2 (A - s)) (8 * s + 2) := by
  unfold Fs
  rw [sum_range_odd (aseq A e) (fun i h => aseq_even A e i h) u]
  apply sum_le_sum
  intro s hs
  rw [mem_range] at hs
  apply le_min
  · unfold aseq
    rw [if_neg (by omega), if_pos (by omega)]
    have hd : ndist (2 * s + 1) (2 * A + 1) = 2 * (A - s) := by
      unfold ndist; rw [if_pos (by omega)]; omega
    rw [hd, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
    exact min_le_left _ _
  · have := hP3 (2 * s + 1) (by omega)
    omega

private lemma aseq_low (A e s : ℕ) (hs : s < A) :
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

/-- Above `i*`, the `j'`-side: count plus `e - 1` if `i*` is inside. -/
private lemma Fs_count_star (A e x y : ℕ) (he1 : 1 ≤ e) (hxy : x ≤ y) (hy : 2 * A + 2 ≤ y) :
    Fs A e x + (y / 2 - x / 2) + (if x ≤ 2 * A + 1 then e - 1 else 0) ≤ Fs A e y := by
  split_ifs with hx
  · have h1 := Fs_count A e x (2 * A + 1) he1 hx
    have h2 : Fs A e (2 * A + 2) = Fs A e (2 * A + 1) + e := by
      rw [show 2 * A + 2 = (2 * A + 1) + 1 by ring, Fs_succ]; simp [aseq]
    have h3 := Fs_count A e (2 * A + 2) y he1 hy
    omega
  · have := Fs_count A e x y he1 hxy
    omega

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

/-- **GC1** (from `core_low` / `core_high`). -/
theorem coupled_margin (A e : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hP3 : ∀ i, 1 ≤ i → aseq A e i ≤ 4 * i - 2)
    (p j p' j' : ℕ) (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j')
    (hne : 0 < p + p') :
    (j + j' + 1) / 2 + Fs A e ((j + j' + 1) / 2) + 1 + Fs A e ((p + 1) / 2) +
        Fs A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fs A e j + (3 * p' / 2 + j' + Fs A e j') := by
  wlog hjj : j' ≤ j generalizing p j p' j'
  · have := this p' j' p j hj' hp' hj hp (by omega) (by omega)
    rw [show j' + j = j + j' by ring] at this
    omega
  have hmm : Fs A e ((j + j' + 1) / 2) + Fs A e ((p + 1) / 2) =
      Fs A e (min ((p + 1) / 2) ((j + j' + 1) / 2)) +
        Fs A e (max ((p + 1) / 2) ((j + j' + 1) / 2)) := by
    rcases le_total ((p + 1) / 2) ((j + j' + 1) / 2) with h | h
    · rw [min_eq_left h, max_eq_right h, add_comm]
    · rw [min_eq_right h, max_eq_left h]
  have hwj : max ((p + 1) / 2) ((j + j' + 1) / 2) ≤ j := max_le (by omega) (by omega)
  have huw := min_add_max ((p + 1) / 2) ((j + j' + 1) / 2)
  have hule := min_le_max (a := (p + 1) / 2) (b := (j + j' + 1) / 2)
  have hc2 := Fs_count A e ((p' + 1) / 2) j' he1 (by omega)
  by_cases hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1
  · have hU := Fs_low A e _ hP3 hu
    have hc1 := Fs_count A e _ j he1 hwj
    have hcore := core_low A p j p' j' hj hp hj' hp' hjj hne hu
    generalize min ((p + 1) / 2) ((j + j' + 1) / 2) = u at *
    generalize max ((p + 1) / 2) ((j + j' + 1) / 2) = w at *
    omega
  · have hu' : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2) := by omega
    have hw : 2 * A + 2 ≤ max ((p + 1) / 2) ((j + j' + 1) / 2) := le_trans hu' hule
    have hFu := Fs_high A e _ hu'
    have hFw := Fs_high A e _ hw
    have hFj := Fs_high A e j (le_trans hw hwj)
    have hlow := Fs_low_exact A e (2 * A + 1) le_rfl
    rw [show (2 * A + 1) / 2 = A by omega] at hlow
    have hGu := G_le_psi e ((min ((p + 1) / 2) ((j + j' + 1) / 2) - (2 * A + 2)) / 2)
    have hB : (max ((p + 1) / 2) ((j + j' + 1) / 2) - (2 * A + 2)) / 2 ≤ (j - (2 * A + 2)) / 2 := by
      omega
    have hsplit : ∑ t ∈ range ((max ((p + 1) / 2) ((j + j' + 1) / 2) - (2 * A + 2)) / 2),
          min (1 + padicValNat 2 (t + 1)) e +
        ∑ t ∈ Ico ((max ((p + 1) / 2) ((j + j' + 1) / 2) - (2 * A + 2)) / 2)
          ((j - (2 * A + 2)) / 2), min (1 + padicValNat 2 (t + 1)) e =
        ∑ t ∈ range ((j - (2 * A + 2)) / 2), min (1 + padicValNat 2 (t + 1)) e :=
      sum_range_add_sum_Ico _ hB
    have hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2 := by
      intro s hs
      have := hP3 (2 * s + 1) (by omega)
      rw [aseq_low A e s hs] at this
      omega
    by_cases hj'A : j' ≤ 2 * A + 1
    · have hr'j' : (p' + 1) / 2 / 2 ≤ j' / 2 := by omega
      have hF1 := Fs_low_exact A e j' hj'A
      have hF2 := Fs_low_exact A e ((p' + 1) / 2) (by omega)
      have hsplit2 : ∑ s ∈ range ((p' + 1) / 2 / 2), min (1 + padicValNat 2 (A - s)) e +
          ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2), min (1 + padicValNat 2 (A - s)) e =
          ∑ s ∈ range (j' / 2), min (1 + padicValNat 2 (A - s)) e :=
        sum_range_add_sum_Ico _ hr'j'
      have hcore := core_high_lo A e p j p' j' he1 he hP3low hj hp hj' hp' hjj hj'A hu'
      generalize min ((p + 1) / 2) ((j + j' + 1) / 2) = u at *
      generalize max ((p + 1) / 2) ((j + j' + 1) / 2) = w at *
      omega
    · push_neg at hj'A
      have hc3 := Fs_count_star A e ((p' + 1) / 2) j' he1 (by omega) hj'A
      have hcore := core_high_hi A e p j p' j' he1 he hP3low hj hp hj' hp' hjj hj'A hu'
      generalize min ((p + 1) / 2) ((j + j' + 1) / 2) = u at *
      generalize max ((p + 1) / 2) ((j + j' + 1) / 2) = w at *
      generalize (if (p' + 1) / 2 ≤ 2 * A + 1 then e - 1 else 0) = z at *
      omega

end KrawDev
