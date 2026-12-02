import OMAReductions.R_oeis_a397445_R1_H1_R1

-- Reduction oeis-a397445.R1.H1.R1.H2.R1 of step oeis-a397445.R1.H1.R1.H2
-- Credit: @brightburrow

/-!
Splits the positive multiples of eight outside the powers of two (`n = 4m`, `m` even) into those with `32 ∣ n`
satisfying the weight condition on `μ = n - 1` (`v₂ C(n-1, l) + 2 ≤ l + (l mod 2)` for every label `1 ≤ l ≤ n - 1`)
and the cap `v₂(n - t) ≤ 3t/4 + 3` for `t ≡ 0 (mod 8)`, `16 ≤ t < n`, and the rest.
* H1: `32 ∣ n`, weight and cap hold. The half-matrix 2-adic regrouping of `oeis-a397445.R1.H1.R1.H1.R1.H1` extends to even `m`:
  the column side is summed exactly per column shape (sums `Σ_{c<2m} C(c, t) = C(2m, t+1)` over injective column
  tuples), which recovers the `v₂ m` lost termwise, and the margin inequality holds under the cap.
* H2: `n ≡ 8, 16 (mod 32)`, or the weight condition or the cap fails (below `10^7` the weight fails for 9,784 such
  `n`, first at label 8 or 16; the cap alone fails for about 135 more, all at `t = 16`, e.g. `65552`). For
  `n ≡ 8, 16 (mod 32)` the same route needs a separate treatment of a spike at `t = 8` or `t = 16`.
-/

namespace OMA.R_oeis_a397445_R1_H1_R1_H2_R1

open OMA.S_oeis_a397445 (krawtchouk)

/-- Multiples of 32 outside the powers of two with the weight condition and the cap. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n % 32 = 0 → (¬ ∃ h : ℕ, n = 2 ^ h) →
    (∀ l : ℕ, 1 ≤ l → l ≤ n - 1 → padicValNat 2 ((n - 1).choose l) + 2 ≤ l + l % 2) →
    (∀ t : ℕ, t % 8 = 0 → 16 ≤ t → t < n → padicValNat 2 (n - t) ≤ 3 * t / 4 + 3) →
    (krawtchouk n).permanent ≠ 0

/-- The other multiples of eight outside the powers of two. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n % 8 = 0 → (¬ ∃ h : ℕ, n = 2 ^ h) →
    ¬ (n % 32 = 0 ∧ (∀ l : ℕ, 1 ≤ l → l ≤ n - 1 → padicValNat 2 ((n - 1).choose l) + 2 ≤ l + l % 2) ∧
      (∀ t : ℕ, t % 8 = 0 → 16 ≤ t → t < n → padicValNat 2 (n - t) ≤ 3 * t / 4 + 3)) →
    (krawtchouk n).permanent ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a397445_R1_H1_R1.H2 := by
  intro h1 h2 n hn h8 hp
  by_cases hc : n % 32 = 0 ∧ (∀ l : ℕ, 1 ≤ l → l ≤ n - 1 → padicValNat 2 ((n - 1).choose l) + 2 ≤ l + l % 2) ∧
      (∀ t : ℕ, t % 8 = 0 → 16 ≤ t → t < n → padicValNat 2 (n - t) ≤ 3 * t / 4 + 3)
  · exact h1 n hn hc.1 hp hc.2.1 hc.2.2
  · exact h2 n hn h8 hp hc

end OMA.R_oeis_a397445_R1_H1_R1_H2_R1
