import OMAReductions.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1_H1_R1

-- Reduction oeis-a397445.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1 of step oeis-a397445.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2
-- Credit: @brightburrow

/-!
Splits the orders `n ≡ 12, 20, 28 (mod 32)` (other than `2^a - 4`) that satisfy the weight condition but
not the cap `v₂(n - t) ≤ 3t/4 + 3` (`t ≡ 4 mod 8`, `12 ≤ t < n`), by whether the cap holds for `t ≥ 28`.
* H1: the cap holds for every `t ≥ 28` (so it fails only at `t = 20`; `t = 12` never fails under the weight
  condition). Writing `n = 4m`, this is `v₂(m - i) ≤ 3i + 1` for odd `i ≥ 7`; the half-matrix 2-adic margin
  inequality still holds, because a spike at `i = 5` (at most the weight bound `v₂(m - 5) ≤ 18`) is absorbed
  by the slack at small indices. All 15 exceptions below `10^7` (524308, 1048596, 1572884, …, all with
  `v₂(m - 5) ∈ {17, 18}`) are here.
* H2: the cap fails at some `t ≥ 28`.
-/

namespace OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

open OMA.S_oeis_a397445 (krawtchouk)

/-- Weight condition, cap fails, but holds for `t ≥ 28`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 8 = 4 → n % 32 ≠ 4 → (∀ a : ℕ, n + 4 ≠ 2 ^ a) →
    (∀ l : ℕ, 1 ≤ l → l ≤ n - 1 → padicValNat 2 ((n - 1).choose l) + 2 ≤ l + l % 2) →
    ¬ (∀ t : ℕ, t % 8 = 4 → 12 ≤ t → t < n → padicValNat 2 (n - t) ≤ 3 * t / 4 + 3) →
    (∀ t : ℕ, t % 8 = 4 → 28 ≤ t → t < n → padicValNat 2 (n - t) ≤ 3 * t / 4 + 3) →
    (krawtchouk n).permanent ≠ 0

/-- Weight condition, cap fails at some `t ≥ 28`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 8 = 4 → n % 32 ≠ 4 → (∀ a : ℕ, n + 4 ≠ 2 ^ a) →
    (∀ l : ℕ, 1 ≤ l → l ≤ n - 1 → padicValNat 2 ((n - 1).choose l) + 2 ≤ l + l % 2) →
    ¬ (∀ t : ℕ, t % 8 = 4 → 28 ≤ t → t < n → padicValNat 2 (n - t) ≤ 3 * t / 4 + 3) →
    (krawtchouk n).permanent ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 n h8 h32 hp hw hnc
  by_cases hc : ∀ t : ℕ, t % 8 = 4 → 28 ≤ t → t < n → padicValNat 2 (n - t) ≤ 3 * t / 4 + 3
  · exact h1 n h8 h32 hp hw hnc hc
  · exact h2 n h8 h32 hp hw hc

end OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
