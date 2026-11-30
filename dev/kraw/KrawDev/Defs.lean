import OMAReductions.R_oeis_a397445_R1_H1_R1

/-!
# KrawDev: shared definitions for the half-matrix 2-adic proof

Target family: `n = 4 * m` with `m = 2 ^ b - 1`, i.e. `n = 2 ^ (b + 2) - 4` (12, 28, 60, ...).
Paper proof: https://claude.ai/artifact/Bq6Ym7mQJx1cbMALNBkR17 (section "Proved on paper").

Notation used in every file:
* `μ = 4 * m - 1`, rows of the half matrix are the even rows `2 * i` (`i : Fin (2 * m)`),
  columns are the values `c : Fin (2 * m)`, each used twice (doubled).
* `Rn n i k` is the coefficient in `K_n(i, j) = ∑_k Rn n i k * C(j, k)`.
* `N S h` counts, with binomial weights, the bijections of the `2m` rows onto the doubled
  columns `S × Fin 2`, row `i` carrying label `h i`.
-/

namespace KrawDev

open Finset

/-- Binary digit sum. -/
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- Row factor of the binomial-basis expansion `K_n(i, j) = ∑_k Rn n i k * C(j, k)`. -/
def Rn (n i k : ℕ) : ℤ :=
  if k ≤ i then (-2 : ℤ) ^ k * (((n - 1 - k).choose (i - k) : ℕ) : ℤ) else 0

/-- Weighted count of placements of the `2m` labelled rows on the doubled columns of `S`. -/
def N {m : ℕ} (S : Finset (Fin (2 * m))) (h : Fin (2 * m) → ℕ) : ℤ :=
  ∑ e : Fin (2 * m) ≃ ({j // j ∈ S} × Fin 2), ∏ i, ((((e i).1 : Fin (2 * m)) : ℕ).choose (h i) : ℤ)

/-- Rows that carry a nonzero label. -/
def supp {m : ℕ} (h : Fin (2 * m) → ℕ) : Finset (Fin (2 * m)) := univ.filter fun i => h i ≠ 0

/-- Admissible column maps on the support: every column receives at most two rows. -/
def Adm {m : ℕ} (h : Fin (2 * m) → ℕ) : Finset ((supp h) → Fin (2 * m)) :=
  univ.filter fun ψ => ∀ c : Fin (2 * m), (univ.filter fun i => ψ i = c).card ≤ 2

/-- Columns used by a placement. -/
def img {m : ℕ} {h : Fin (2 * m) → ℕ} (ψ : (supp h) → Fin (2 * m)) : Finset (Fin (2 * m)) :=
  univ.image ψ

/-- Binomial weight of a placement. -/
def wt {m : ℕ} (h : Fin (2 * m) → ℕ) (ψ : (supp h) → Fin (2 * m)) : ℤ :=
  ∏ i : supp h, ((((ψ i : Fin (2 * m)) : ℕ).choose (h i) : ℕ) : ℤ)

end KrawDev
