import OMAReductions.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1

-- Reduction oeis-a397445.R1.H1.R1.H1.R1.H3.R1.H1.R1 of step oeis-a397445.R1.H1.R1.H1.R1.H3.R1.H1
-- Credit: @brightburrow

/-!
Splits the orders `n ≡ 12, 20, 28 (mod 32)` (other than `2^a - 4`) satisfying the weight condition
by the cap `v₂(n - t) ≤ 3t/4 + 3` for every `t ≡ 4 (mod 8)`, `12 ≤ t < n` (the weight condition is
`v₂(n - t) ≤ t` for these `t`).
* H1: the cap holds. Writing `n = 4m`, this is `v₂(m - i) ≤ 3i + 1` for odd `i ≥ 3`, under which the
  half-matrix 2-adic margin inequality holds (`KrawDev.permanent_ne_zero_gen`). With only the weight
  condition it fails: two spikes at the weight cap, e.g. `m ≡ 2A+1 (mod 2^(8A+2))` with
  `A = 2 + 2^17` (dev/kraw/scans/GC1_counterexample.md).
* H2: the weight condition holds but the cap fails (15 values below `10^7`, all with
  `v₂(m - 5) ∈ {17, 18}`: 524308, 1048596, 1572884, …).
-/

namespace OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1_H1_R1

open OMA.S_oeis_a397445 (krawtchouk)

/-- Weight condition and the cap `v₂(n - t) ≤ 3t/4 + 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 8 = 4 → n % 32 ≠ 4 → (∀ a : ℕ, n + 4 ≠ 2 ^ a) →
    (∀ l : ℕ, 1 ≤ l → l ≤ n - 1 → padicValNat 2 ((n - 1).choose l) + 2 ≤ l + l % 2) →
    (∀ t : ℕ, t % 8 = 4 → 12 ≤ t → t < n → padicValNat 2 (n - t) ≤ 3 * t / 4 + 3) →
    (krawtchouk n).permanent ≠ 0

/-- Weight condition, cap fails. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 8 = 4 → n % 32 ≠ 4 → (∀ a : ℕ, n + 4 ≠ 2 ^ a) →
    (∀ l : ℕ, 1 ≤ l → l ≤ n - 1 → padicValNat 2 ((n - 1).choose l) + 2 ≤ l + l % 2) →
    ¬ (∀ t : ℕ, t % 8 = 4 → 12 ≤ t → t < n → padicValNat 2 (n - t) ≤ 3 * t / 4 + 3) →
    (krawtchouk n).permanent ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 n h8 h32 hp hw
  by_cases hc : ∀ t : ℕ, t % 8 = 4 → 12 ≤ t → t < n → padicValNat 2 (n - t) ≤ 3 * t / 4 + 3
  · exact h1 n h8 h32 hp hw hc
  · exact h2 n h8 h32 hp hw hc

end OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1_H1_R1
