import KrawDev.Basis

/-!
# C0. Expanding one half block

The block in `paired_blocks_cert` has entries `K_{4m}(2i, c)` with `c` running over `S`, each
column doubled. Expanding every entry with **B1** and multiplying out
(`Finset.prod_univ_sum`, then `Finset.sum_comm`) gives a sum over label functions
`h : Fin (2m) → Fin (4m)`. Reindexing the permutation `σ` by `ec.symm` turns
`∑_σ ∏_i C((ec.symm (σ i)).1, h i)` into `N S h`.
-/

namespace KrawDev

open Finset

/-- **C0** -/
theorem half_block_eq_sum (m : ℕ) (S : Finset (Fin (2 * m)))
    (ec : {j // j ∈ S} × Fin 2 ≃ Fin (2 * m)) :
    (Matrix.of fun (i j : Fin (2 * m)) =>
        OMA.S_oeis_a397445.krawtchouk (4 * m)
          ⟨2 * i.val, by have := i.isLt; omega⟩
          (((ec.symm j).1.val).castLE (by omega))).permanent =
      ∑ h : Fin (2 * m) → Fin (4 * m),
        (∏ i : Fin (2 * m), Rn (4 * m) (2 * i.val) (h i).val) * N S (fun i => (h i).val) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  simp only [Matrix.transpose_apply, Matrix.of_apply, krawtchouk_eq_sum_Rn, Fin.val_castLE]
  simp_rw [Finset.sum_range (fun k => Rn (4 * m) _ k * _), Finset.prod_univ_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  simp_rw [Finset.prod_mul_distrib]
  rw [← Finset.mul_sum]
  congr 1
  unfold N
  exact Equiv.sum_comp (Equiv.equivCongr (Equiv.refl _) ec.symm)
    (fun e : Fin (2 * m) ≃ ({j // j ∈ S} × Fin 2) =>
      ∏ i, ((((e i).1 : Fin (2 * m)) : ℕ).choose (h i).val : ℤ))

end KrawDev
