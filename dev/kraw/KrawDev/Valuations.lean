import KrawDev.Defs

/-!
# V. 2-adic valuation facts (pure number theory, independent of the matrix)

Family: `m = 2 ^ b - 1` (`b ≥ 1`), so `2m = 2^(b+1) - 2` and `μ = 4m - 1 = 2^(b+2) - 5`.
Useful Mathlib: `Nat.sub_one_mul_padicValNat_factorial` (Legendre: `v2(n!) = n - s2 n`),
`padicValNat_choose` / `padicValNat_choose'` (Kummer, carries), `Nat.digits` lemmas,
`padicValNat.mul`, `padicValNat.div_of_dvd`.
-/

namespace KrawDev

open Finset

/-- **V0** Legendre in the form used below. -/
theorem padicValNat_two_factorial (n : ℕ) : padicValNat 2 n.factorial + s2 n = n := by
  sorry

/-- **V0'** `v2 C(2m, m) = s2 m` (any `m`). -/
theorem padicValNat_centralBinom (m : ℕ) : padicValNat 2 ((2 * m).choose m) = s2 m := by
  sorry

/-- **V1a** Weights: `μ = 2^(b+2) - 5` has a single zero bit below its top (bit 2), so every
carry chain in `k + (μ - k)` starts at bit 2 and runs over set bits of `k`; `L` carries force
`k ≥ 2^(L+2) - 4`. Hence `v2 C(μ, k) ≤ k - 2 + (k % 2)` for `1 ≤ k ≤ μ`. -/
theorem weight_bound (b : ℕ) (hb : 1 ≤ b) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ (b + 2) - 5) :
    padicValNat 2 ((2 ^ (b + 2) - 5).choose k) + 2 ≤ k + k % 2 := by
  sorry

/-- **V1b** An odd number of elements out of an even set: `C(2r, k)` is even for odd `k`
(`k * C(2r, k) = 2r * C(2r-1, k-1)`). -/
theorem two_dvd_choose_even_odd (r k : ℕ) (hk : k % 2 = 1) : 2 ∣ (2 * r).choose k := by
  sorry

/-- **V2** Falling factorial: `2m - i = 2^(b+1) - (i + 2)` with `i + 2 < 2^(b+1)`, so
`v2((2m)_p) = v2((p+1)!)`. -/
theorem falling_factorial_val (b : ℕ) (p : ℕ) (hp : p ≤ 2 * (2 ^ b - 1)) :
    padicValNat 2 ((2 * (2 ^ b - 1)).factorial) =
      padicValNat 2 ((2 * (2 ^ b - 1) - p).factorial) + padicValNat 2 ((p + 1).factorial) := by
  sorry

/-- **V3** Binomial for `m = 2^b - 1` (all ones): with `m - j` the bitwise complement of `j`,
Kummer gives `v2 C(2m - j - j', m - j) = s2 m - 1 + s2 (j + j' + 1) - s2 j - s2 j'`. -/
theorem binom_val (b j j' : ℕ) (hj : j ≤ 2 ^ b - 1) (hj' : j' ≤ 2 ^ b - 1) :
    padicValNat 2 ((2 * (2 ^ b - 1) - j - j').choose (2 ^ b - 1 - j)) + s2 j + s2 j' + 1 =
      s2 (2 ^ b - 1) + s2 (j + j' + 1) := by
  sorry

end KrawDev
