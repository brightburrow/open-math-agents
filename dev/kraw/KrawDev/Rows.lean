import KrawDev.Valuations

/-!
# R. Row factors

`Rn (4m) (2i) k = (-2)^k C(μ - k, 2i - k)` and `C(μ, k) C(μ - k, 2i - k) = C(μ, 2i) C(2i, k)`
(`Nat.choose_mul`). So `v2 Rn = k + v2 C(μ,2i) + v2 C(2i,k) - v2 C(μ,k)`
`≥ v2 C(μ,2i) + (k - v2 C(μ,k)) + (k % 2) ≥ v2 C(μ,2i) + 2` by **V1a**, **V1b**.
-/

namespace KrawDev

open Finset

/-- **R0** -/
theorem Rn_zero (n i : ℕ) : Rn n i 0 = (((n - 1).choose i : ℕ) : ℤ) := by
  sorry

/-- **R1** One labelled row gains two powers of 2 over the baseline `C(μ, 2i)`. -/
theorem Rn_dvd (b : ℕ) (hb : 1 ≤ b) (i k : ℕ) (hi : i < 2 * (2 ^ b - 1)) (hk : 1 ≤ k) :
    (2 : ℤ) ^ (padicValNat 2 ((4 * (2 ^ b - 1) - 1).choose (2 * i)) + 2) ∣
      Rn (4 * (2 ^ b - 1)) (2 * i) k := by
  sorry

/-- **R2** Product over the rows (from R0, R1 and `Finset.prod` divisibility). -/
theorem prod_Rn_dvd (b : ℕ) (hb : 1 ≤ b) (h : Fin (2 * (2 ^ b - 1)) → ℕ) :
    (2 : ℤ) ^ ((∑ i : Fin (2 * (2 ^ b - 1)),
        padicValNat 2 ((4 * (2 ^ b - 1) - 1).choose (2 * i.val))) + 2 * (supp h).card) ∣
      ∏ i : Fin (2 * (2 ^ b - 1)), Rn (4 * (2 ^ b - 1)) (2 * i.val) (h i) := by
  sorry

end KrawDev
