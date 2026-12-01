import OMAReductions.R_oeis_a397445_R1_H1_R1_H1_R1

-- Reduction oeis-a397445.R1.H1.R1.H1.R1.H3.R1 of step oeis-a397445.R1.H1.R1.H1.R1.H3
-- Credit: @brightburrow

/-!
Splits `n ≡ 12, 20, 28 (mod 32)` (other than `2^a - 4`) by the weight condition on `μ = n - 1`:
`v₂ C(n-1, l) + 2 ≤ l + (l mod 2)` for every label `1 ≤ l ≤ n - 1`.
* H1: the weight condition holds. Writing `n = 4m` (`m` odd), the half-matrix 2-adic regrouping of
  `oeis-a397445.R1.H1.R1.H1.R1.H1` goes through with the margin inequality for general odd `m`
  (`KrawDev.permanent_ne_zero_gen`).
* H2: the weight condition fails at some label (e.g. `n - t` with a large power of 2 for a small `t`,
  such as 8204 and 16396), where a different bound is needed.
-/

namespace OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1

open OMA.S_oeis_a397445 (krawtchouk)

/-- Orders `n ≡ 12, 20, 28 (mod 32)`, other than `2^a - 4`, satisfying the weight condition. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 8 = 4 → n % 32 ≠ 4 → (∀ a : ℕ, n + 4 ≠ 2 ^ a) →
    (∀ l : ℕ, 1 ≤ l → l ≤ n - 1 → padicValNat 2 ((n - 1).choose l) + 2 ≤ l + l % 2) →
    (krawtchouk n).permanent ≠ 0

/-- Orders `n ≡ 12, 20, 28 (mod 32)`, other than `2^a - 4`, where the weight condition fails. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 8 = 4 → n % 32 ≠ 4 → (∀ a : ℕ, n + 4 ≠ 2 ^ a) →
    ¬ (∀ l : ℕ, 1 ≤ l → l ≤ n - 1 → padicValNat 2 ((n - 1).choose l) + 2 ≤ l + l % 2) →
    (krawtchouk n).permanent ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a397445_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 n h8 h32 hp
  by_cases hw : ∀ l : ℕ, 1 ≤ l → l ≤ n - 1 → padicValNat 2 ((n - 1).choose l) + 2 ≤ l + l % 2
  · exact h1 n h8 h32 hp hw
  · exact h2 n h8 h32 hp hw

end OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1
