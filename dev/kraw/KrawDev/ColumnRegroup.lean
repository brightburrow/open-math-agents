import KrawDev.Defs

/-!
# C1. Regrouping the bijections by where the labelled rows go

Fix `S` with `S.card = m` and labels `h`. Group the bijections
`e : Fin (2m) ≃ S × Fin 2` by `ψ i = (e i).1` restricted to the labelled rows `supp h`.
Rows with label `0` contribute `C(c, 0) = 1`, so the product only depends on `ψ`.
Given an admissible `ψ` with `img ψ ⊆ S`, the number of bijections restricting to it is
`2 ^ (img ψ).card * (2m - p)!` with `p = (supp h).card`:
each used column picks which of its two copies each of its (one or two) labelled rows takes
(2 ways per used column), and the `2m - p` unlabelled rows fill the `2m - p` remaining copies
bijectively. A restriction that is not admissible (some column hit 3+ times) or leaves `S`
has no extension.
-/

namespace KrawDev

open Finset

/-- **C1** -/
theorem N_eq_sum_Adm (m : ℕ) (S : Finset (Fin (2 * m))) (hS : S.card = m)
    (h : Fin (2 * m) → ℕ) :
    N S h = ∑ ψ ∈ (Adm h).filter (fun ψ => img ψ ⊆ S),
      (2 : ℤ) ^ (img ψ).card * ((2 * m - (supp h).card).factorial : ℤ) * wt h ψ := by
  sorry

/-- **C1'** (special case `h = 0`, from C1 or directly: every bijection counts 1). -/
theorem N_zero (m : ℕ) (S : Finset (Fin (2 * m))) (hS : S.card = m) :
    N S (fun _ => 0) = ((2 * m).factorial : ℤ) := by
  sorry

end KrawDev
