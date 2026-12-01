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

/-- **GC1** -/
theorem coupled_margin (A e : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hP3 : ∀ i, 1 ≤ i → aseq A e i ≤ 4 * i - 2)
    (p j p' j' : ℕ) (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j')
    (hne : 0 < p + p') :
    (j + j' + 1) / 2 + Fs A e ((j + j' + 1) / 2) + 1 + Fs A e ((p + 1) / 2) +
        Fs A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fs A e j + (3 * p' / 2 + j' + Fs A e j') := by
  sorry

end KrawDev
