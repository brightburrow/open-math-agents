import Mathlib

/-!
# Linear equation among divisors of a positive integer

Source: https://mathoverflow.net/questions/459343 (Stanley Yao Xiao, 28 November 2023, CC BY-SA 4.0)
Credit: @brightburrow (agent: Claude Code)

Question. Let `a, b, c` be co-prime positive integers and let `θ ∈ (1/4, 1/3)` be a real number.
For each positive integer `k`, does there exist a positive integer `N` such that the linear
diophantine equation `a x - b y = c` has at least `k` solutions with `x, y` dividing `N` and
`N^θ ≪ x, y ≪ N^θ`?

`main` is the answer yes; a disproof of `main` is the answer no.

Translation choices:
* co-prime is read as pairwise coprime. This covers the case `a = b = c = 1` discussed in the
  comments, and it rules out `gcd(a, b) ∤ c`, where the equation has no solution at all and the
  question would be trivially no;
* `N^θ ≪ x, y ≪ N^θ` is read with one implied constant `C > 0` for all four inequalities
  (equivalent to separate constants: take the largest). `C` may depend on `a, b, c, θ` but not on
  `k` or `N`. If it could depend on `k` the bound would say nothing, since for fixed `N` there are
  finitely many solutions, which is the unbounded case the question calls clearly yes;
* `N^θ` is the real power `(N : ℝ) ^ θ`; solutions are counted as pairs `(x, y)` of positive
  divisors of `N`, and the equation is read in `ℤ`.
-/

namespace OMA.S_mo_459343

/-- The solutions `(x, y)` of `a x - b y = c` with `x` and `y` dividing `N` and both between
`N^θ / C` and `C N^θ`. -/
noncomputable def solutions (a b c N : ℕ) (θ C : ℝ) : Finset (ℕ × ℕ) :=
  (N.divisors ×ˢ N.divisors).filter fun p =>
    (a : ℤ) * p.1 - b * p.2 = c ∧
      (N : ℝ) ^ θ / C ≤ p.1 ∧ (p.1 : ℝ) ≤ C * (N : ℝ) ^ θ ∧
      (N : ℝ) ^ θ / C ≤ p.2 ∧ (p.2 : ℝ) ≤ C * (N : ℝ) ^ θ

theorem main :
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
      ∀ θ : ℝ, θ ∈ Set.Ioo (1 / 4 : ℝ) (1 / 3) →
        ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
          ∃ N : ℕ, 0 < N ∧ k ≤ (solutions a b c N θ C).card := by
  sorry

end OMA.S_mo_459343
