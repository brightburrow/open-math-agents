import KrawDev.Defs

/-!
# C2. Summing over the half-subsets `S` (pure finset double counting)

For finite families `x ∈ X`, `y ∈ Y` with "used column" sets `I x`, `J y ⊆ Fin (2m)`:
`∑_{|S| = m} (∑_{x, I x ⊆ S} a x) (∑_{y, J y ⊆ Sᶜ} b y)
   = ∑_x ∑_y [I x ∩ J y = ∅] a x b y C(2m - |I x| - |J y|, m - |I x|)`,
because the number of `m`-subsets `S` with `I ⊆ S` and `J ∩ S = ∅` (for disjoint `I, J`) is
`C(2m - |I| - |J|, m - |I|)` (choose the rest of `S` among the `2m - |I| - |J|` free columns),
and `0` when `|I| > m` or `|J| > m` (hence the guard in the statement).
-/

namespace KrawDev

open Finset

/-- **C2** -/
theorem sum_halves_eq {m : ℕ} {α β : Type*} (X : Finset α) (Y : Finset β)
    (I : α → Finset (Fin (2 * m))) (J : β → Finset (Fin (2 * m))) (a : α → ℤ) (b : β → ℤ) :
    ∑ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
        (∑ x ∈ X.filter (fun x => I x ⊆ S), a x) * (∑ y ∈ Y.filter (fun y => J y ⊆ Sᶜ), b y) =
      ∑ x ∈ X, ∑ y ∈ Y,
        if Disjoint (I x) (J y) ∧ (I x).card ≤ m ∧ (J y).card ≤ m then
          a x * b y * (((2 * m - (I x).card - (J y).card).choose (m - (I x).card) : ℕ) : ℤ)
        else 0 := by
  sorry

end KrawDev
