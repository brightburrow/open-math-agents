import KrawDev.ColumnExpansion
import KrawDev.ColBound
import KrawDev.Rows

/-!
# M. Assembly: `per K_n ≠ 0` for `n = 2^a - 4`

With `m = 2^b - 1`, `n = 4m = 2^(b+2) - 4`, `μ = n - 1`:
1. `paired_blocks_cert m`: `per K_n = (-1)^m ∑_{|S| = m} f S f Sᶜ`, `f S` = half block (any `ec`).
2. **C0**: `f S = ∑_h A h · N S h` with `A h = ∏_i Rn n (2i) (h i)`.
3. `∑_S f S f Sᶜ = ∑_{h, g} A h A g ∑_S N S h N Sᶜ g`.
4. `(h, g) = (0, 0)`: `A 0 = ∏_i C(μ, 2i)` (**R0**), `∑_S N S 0 N Sᶜ 0 = C(2m, m) ((2m)!)²` (**LEAD**).
   Its valuation is exactly `V := 2 ∑_i v2 C(μ,2i) + 2 v2 (2m)! + s2 m` (**V0'**).
5. Otherwise `2^(V+1)` divides the term: **R2** for `A h`, `A g` and **K** for the `S`-sum.
6. So `per K_n = ±(L + R)` with `v2 L = V`, `2^(V+1) ∣ R`, hence `≠ 0`.
-/

namespace KrawDev

open Finset

/-- **LEAD** -/
theorem lead_sum (m : ℕ) :
    ∑ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
        N S (fun _ => 0) * N Sᶜ (fun _ => 0) =
      (((2 * m).choose m : ℕ) : ℤ) * ((2 * m).factorial : ℤ) ^ 2 := by
  sorry

/-- **M** The family theorem. -/
theorem permanent_ne_zero_family (b : ℕ) (hb : 1 ≤ b) :
    (OMA.S_oeis_a397445.krawtchouk (4 * (2 ^ b - 1))).permanent ≠ 0 := by
  sorry

/-- **M'** In the form used by the reduction. -/
theorem permanent_ne_zero_two_pow_sub_four (a : ℕ) (ha : 3 ≤ a) :
    (OMA.S_oeis_a397445.krawtchouk (2 ^ a - 4)).permanent ≠ 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  have h4 : 2 ^ (b + 2) - 4 = 4 * (2 ^ b - 1) := by
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    rw [pow_add]; omega
  rw [h4]
  exact permanent_ne_zero_family b (by omega)

end KrawDev
