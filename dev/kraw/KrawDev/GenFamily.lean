import KrawDev.GenMargin
import KrawDev.ColumnExpansion
import KrawDev.ColumnRegroup
import KrawDev.SubsetSum
import KrawDev.Rows

/-!
# GF. The general family: `n = 4m`, `m` odd, weight condition ⟹ `per K_n ≠ 0`

Same assembly as `Main.lean`, with the family-specific lemmas replaced:
`Rn_dvd` → `Rn_dvd_gen` (weight hypothesis instead of V1a), `col_bound` → `col_bound_gen`
(G1, G2 and GM1 instead of V2, V3).
-/

namespace KrawDev

open Finset

/-- Weight condition on `μ = 4m - 1`. -/
abbrev Weights (m : ℕ) : Prop :=
  ∀ l, 1 ≤ l → l ≤ 4 * m - 1 → padicValNat 2 ((4 * m - 1).choose l) + 2 ≤ l + l % 2

/-- **GF1** (as R1, with the weight hypothesis). -/
theorem Rn_dvd_gen (m : ℕ) (hw : Weights m) (i k : ℕ) (hi : i < 2 * m) (hk : 1 ≤ k) :
    (2 : ℤ) ^ (padicValNat 2 ((4 * m - 1).choose (2 * i)) + 2) ∣ Rn (4 * m) (2 * i) k := by
  sorry

/-- **GF2** (as R2). -/
theorem prod_Rn_dvd_gen (m : ℕ) (hw : Weights m) (h : Fin (2 * m) → ℕ) :
    (2 : ℤ) ^ ((∑ i : Fin (2 * m), padicValNat 2 ((4 * m - 1).choose (2 * i.val))) +
        2 * (supp h).card) ∣
      ∏ i : Fin (2 * m), Rn (4 * m) (2 * i.val) (h i) := by
  sorry

/-- **GF3** (as K): from C1, C2, G1, G2, GM1, GM2. -/
theorem col_bound_gen (m : ℕ) (hm : m % 2 = 1) (hw : Weights m) (h g : Fin (2 * m) → ℕ)
    (hne : (supp h).Nonempty ∨ (supp g).Nonempty) :
    (2 : ℤ) ^ (2 * padicValNat 2 ((2 * m).factorial) + s2 m + 1) ∣
      (2 : ℤ) ^ (2 * (supp h).card + 2 * (supp g).card) *
        ∑ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
          N S h * N Sᶜ g := by
  sorry

/-- **GF4** The general theorem (assembly as in `Main.permanent_ne_zero_family`). -/
theorem permanent_ne_zero_gen (m : ℕ) (hm : m % 2 = 1) (hw : Weights m) :
    (OMA.S_oeis_a397445.krawtchouk (4 * m)).permanent ≠ 0 := by
  sorry

end KrawDev
