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

/-- **B1** -/
theorem krawtchouk_eq_sum_Rn (n : ℕ) (i j : Fin n) :
    OMA.S_oeis_a397445.krawtchouk n i j =
      ∑ k ∈ range n, Rn n i.val k * ((j.val.choose k : ℕ) : ℤ) := by
  sorry

end KrawDev
