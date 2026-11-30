import KrawDev.ColumnRegroup
import KrawDev.SubsetSum
import KrawDev.Valuations

/-!
# K. The column-side bound (the heart of the argument)

For `m = 2^b - 1` and labels `h, g` not both zero, every term of
`∑_{|S| = m} N S h * N Sᶜ g` beats the leading valuation.

Proof plan:
1. Rewrite both `N` with **C1** and the double sum over `S` with **C2**
   (`X = Adm h`, `I = img`, `a ψ = 2^|img ψ| (2m - p)! wt h ψ`; same for `g`).
2. Each surviving term is `2^(j + j') (2m - p)! (2m - p')! wt wt' C(2m - j - j', m - j)` with
   `p = |supp h|`, `j = |img ψ| ≤ p`, `j = 0 ↔ p = 0`.
3. Valuation: by **V2**, `v2 (2m - p)! = v2 (2m)! - v2 (p+1)!`; by **V0** `v2 (p+1)! = p + 1 - s2 (p+1)`;
   by **V3** `v2 C(...) = s2 m - 1 + s2 (j+j'+1) - s2 j - s2 j'`. With the extra `2^(2p + 2p')`:
   total − (2 v2 (2m)! + s2 m) = (j - s2 j) + (j' - s2 j') + (p - 1 + s2 (p+1)) + (p' - 1 + s2 (p'+1))
   + s2 (j+j'+1) - 1 ≥ 1, since `p - 1 + s2 (p+1) ≥ 1` for `p ≥ 1`, `= 0` for `p = 0`, and `s2 (·+1) ≥ 1`.
4. A sum of terms each divisible by `2^E` is divisible by `2^E` (`Finset.dvd_sum`).
-/

namespace KrawDev

open Finset

/-- **K** -/
theorem col_bound (b : ℕ) (hb : 1 ≤ b) (h g : Fin (2 * (2 ^ b - 1)) → ℕ)
    (hne : (supp h).Nonempty ∨ (supp g).Nonempty) :
    (2 : ℤ) ^ (2 * padicValNat 2 ((2 * (2 ^ b - 1)).factorial) + s2 (2 ^ b - 1) + 1) ∣
      (2 : ℤ) ^ (2 * (supp h).card + 2 * (supp g).card) *
        ∑ S ∈ (univ : Finset (Finset (Fin (2 * (2 ^ b - 1))))).filter
            (fun S => S.card = 2 ^ b - 1),
          N S h * N Sᶜ g := by
  sorry

end KrawDev
