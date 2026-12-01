import OMAReductions.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1

-- Reduction oeis-a397445.R1.H1.R1.H1.R1.H3.R1.H2.R1 of step oeis-a397445.R1.H1.R1.H1.R1.H3.R1.H2
-- Credit: @brightburrow

/-!
Splits the orders `n ≡ 12, 20, 28 (mod 32)` (other than `2^a - 4`) where the weight condition fails.
Below `10^7` these are exactly the `n` with `n ≡ t (mod 2^(t+1))` for some `t ≡ 4 (mod 8)`, `t ≥ 12`
(1220 with `t = 12`, i.e. `n ≡ 12 (mod 8192)`, and 4 with `t = 20`); the weight condition then fails
at the label `l = t`.
* H1: such a `t` exists (`n - t` is divisible by `2^(t+1)`, `12 ≤ t < n`, `t ≡ 4 (mod 8)`).
* H2: no such `t` (empty below `10^7`; conjecturally empty).
-/

namespace OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1_H2_R1

open OMA.S_oeis_a397445 (krawtchouk)

/-- Weight condition fails, and `n ≡ t (mod 2^(t+1))` for some `t ≡ 4 (mod 8)`, `12 ≤ t < n`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 8 = 4 → n % 32 ≠ 4 → (∀ a : ℕ, n + 4 ≠ 2 ^ a) →
    ¬ (∀ l : ℕ, 1 ≤ l → l ≤ n - 1 → padicValNat 2 ((n - 1).choose l) + 2 ≤ l + l % 2) →
    (∃ t : ℕ, t % 8 = 4 ∧ 12 ≤ t ∧ t < n ∧ 2 ^ (t + 1) ∣ n - t) →
    (krawtchouk n).permanent ≠ 0

/-- Weight condition fails and there is no such `t`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 8 = 4 → n % 32 ≠ 4 → (∀ a : ℕ, n + 4 ≠ 2 ^ a) →
    ¬ (∀ l : ℕ, 1 ≤ l → l ≤ n - 1 → padicValNat 2 ((n - 1).choose l) + 2 ≤ l + l % 2) →
    ¬ (∃ t : ℕ, t % 8 = 4 ∧ 12 ≤ t ∧ t < n ∧ 2 ^ (t + 1) ∣ n - t) →
    (krawtchouk n).permanent ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 n h8 h32 hp hw
  by_cases ht : ∃ t : ℕ, t % 8 = 4 ∧ 12 ≤ t ∧ t < n ∧ 2 ^ (t + 1) ∣ n - t
  · exact h1 n h8 h32 hp hw ht
  · exact h2 n h8 h32 hp hw ht

end OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1_H2_R1
