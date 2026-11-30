import KrawDev.Defs

/-!
# B1. Binomial-basis expansion of the Krawtchouk entries

`(1 - x)^j = ∑_k C(j,k) (-2x)^k (1 + x)^(j-k)`, so
`K_n(i, j) = [x^i] (1+x)^(n-1-j) (1-x)^j = ∑_k (-2)^k C(j,k) C(n-1-k, i-k)`.
(The merged module has the same fact as the *private* lemma `krawtchouk_binomial_basis`;
private lemmas cannot be imported, so it is re-proved here. Copying its proof is fine.)
-/

namespace KrawDev

open Finset

open OMA.S_oeis_a397445 (krawtchouk)

open Polynomial in
private lemma krawtchouk_binomial_basis' (n : ℕ) (i j : Fin n) :
    krawtchouk n i j = ∑ k ∈ range (j.val + 1),
      if k ≤ i.val then (-2 : ℤ)^k * (j.val.choose k : ℤ) *
        ((n - 1 - k).choose (i.val - k) : ℤ) else 0 := by
  let N := n - 1
  have hj : j.val ≤ N := by dsimp [N]; omega
  have hsub : (1 - Polynomial.X : Polynomial ℤ) = (Polynomial.C (-2 : ℤ) * Polynomial.X) + (1 + Polynomial.X) := by
    norm_num
    ring
  unfold krawtchouk
  rw [← OMA.R_oeis_a397445_R1.coeff_explicit, hsub, add_pow (Polynomial.C (-2 : ℤ) * Polynomial.X) (1 + Polynomial.X) j.val,
    Finset.mul_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k hk
  have hkj : k ≤ j.val := by simpa using hk
  have he : (N - j.val) + (j.val - k) = N - k := by omega
  simp only [mul_pow, ← map_pow]
  rw [show (1 + Polynomial.X : Polynomial ℤ) ^ (N - j.val) *
      (Polynomial.C ((-2 : ℤ) ^ k) * Polynomial.X ^ k * (1 + Polynomial.X) ^ (j.val - k) *
        (j.val.choose k : Polynomial ℤ)) =
      Polynomial.C ((-2 : ℤ) ^ k * (j.val.choose k : ℤ)) *
        (Polynomial.X ^ k * (1 + Polynomial.X) ^ (N - k)) by
    rw [map_mul, ← he, pow_add, map_natCast]
    ac_rfl]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_one_add_X_pow]
  split_ifs <;> simp [N]

/-- **B1** -/
theorem krawtchouk_eq_sum_Rn (n : ℕ) (i j : Fin n) :
    OMA.S_oeis_a397445.krawtchouk n i j =
      ∑ k ∈ range n, Rn n i.val k * ((j.val.choose k : ℕ) : ℤ) := by
  rw [krawtchouk_binomial_basis']
  have hsub : range (j.val + 1) ⊆ range n := range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro k _
    unfold Rn
    split_ifs <;> ring
  · intro k _ hk
    have : j.val < k := by simp at hk; omega
    simp [Nat.choose_eq_zero_of_lt this]

end KrawDev
