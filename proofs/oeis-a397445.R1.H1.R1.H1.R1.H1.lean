import OMAReductions.R_oeis_a397445_R1_H1_R1_H1_R1

-- Step oeis-a397445.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a397445.R1.H1.R1.H1.R1
-- Credit: @brightburrow

/-!
`per K_n ≠ 0` for every `n = 2^a - 4` (a ≥ 3), by a half-matrix 2-adic regrouping.

`paired_blocks_cert` (merged in R1.H1.R1) writes `per K_{4m} = ± ∑_{|S|=m} f S f Sᶜ`. Expanding each
entry in the binomial basis `K(2i, c) = ∑_k Rn(2i,k) C(c,k)` gives
`∑_S f S f Sᶜ = ∑_{h,g} A h A g ∑_S N S h N Sᶜ g` over label functions `h, g`. Grouping the column
placements by the columns they use and counting the subsets `S` produces the binomial
`C(2m - j - j', m - j)`, which supplies the powers of 2 that a termwise bound on the full matrix lacks.
For `m = 2^b - 1` every term with a nonzero label is divisible by `2^(V+1)`, while the all-zero term
`(∏ C(4m-1,2i))² C(2m,m) ((2m)!)²` has valuation exactly `V`.
-/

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

/-- Bijections extending a fixed injection on `A`: there are `(|α| - |A|)!` of them. -/
private lemma card_extend {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Finset α) (g : A → β) (hg : Function.Injective g)
    (hc : Fintype.card α = Fintype.card β) :
    (univ.filter fun e : α ≃ β => ∀ a : A, e a = g a).card
      = (Fintype.card α - A.card).factorial := by
  classical
  let Φ : {e : α ≃ β // ∀ a : A, e a = g a} ≃ ({a // a ∉ A} ≃ {b // b ∉ Set.range g}) :=
    { toFun := fun e => e.1.subtypeEquiv (fun a => by
          constructor
          · rintro ha ⟨a', ha'⟩
            have h1 : e.1 a' = e.1 a := (e.2 a').trans ha'
            exact ha (by rw [← e.1.injective h1]; exact a'.2)
          · intro hb ha
            exact hb ⟨⟨a, ha⟩, (e.2 ⟨a, ha⟩).symm⟩)
      invFun := fun f => ⟨(Equiv.sumCompl (· ∈ A)).symm.trans
          ((Equiv.sumCongr (Equiv.ofInjective g hg) f).trans
            (Equiv.sumCompl (· ∈ Set.range g))), fun a => by simp⟩
      left_inv := by
        rintro ⟨e, he⟩
        ext x
        by_cases hx : x ∈ A
        · simp [hx, he ⟨x, hx⟩]
        · simp [hx]
      right_inv := by
        intro f
        ext x
        simp [x.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr Φ]
  have hP : Fintype.card {a // a ∉ A} = Fintype.card α - A.card := by
    simp
  have hQ : Fintype.card {b // b ∉ Set.range g} = Fintype.card α - A.card := by
    rw [Fintype.card_subtype_compl, hc]
    congr 1
    rw [← Fintype.card_coe A]
    exact Set.card_range_of_injective hg
  rw [Fintype.card_equiv (Fintype.equivOfCardEq (hP.trans hQ.symm)), hP]

/-- Copy bits that keep a map with fibers of size `≤ 2` injective: `2` per used value. -/
private lemma card_fiber_inj {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] (ψ : ι → γ) (hψ : ∀ c, (univ.filter fun i => ψ i = c).card ≤ 2) :
    (univ.filter fun b : ι → Fin 2 => ∀ i j, ψ i = ψ j → b i = b j → i = j).card
      = 2 ^ (univ.image ψ).card := by
  classical
  let Φ : {b : ι → Fin 2 // ∀ i j, ψ i = ψ j → b i = b j → i = j} ≃
      ((c : γ) → ({i // ψ i = c} ↪ Fin 2)) :=
    { toFun := fun b c => ⟨fun i => b.1 i.1, fun i j hij =>
          Subtype.ext (b.2 i.1 j.1 (i.2.trans j.2.symm) hij)⟩
      invFun := fun f => ⟨fun i => f (ψ i) ⟨i, rfl⟩, fun i j hij hb => by
          have key : ∀ k c (hk : ψ k = c), f c ⟨k, hk⟩ = f (ψ k) ⟨k, rfl⟩ := by
            intro k c hk; subst hk; rfl
          simp only at hb
          rw [← key i (ψ j) hij] at hb
          exact congrArg Subtype.val ((f (ψ j)).injective hb)⟩
      left_inv := fun b => rfl
      right_inv := by
        intro f
        funext c
        ext ⟨i, hi⟩
        subst hi
        rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr Φ, Fintype.card_pi]
  simp only [Fintype.card_embedding_eq, Fintype.card_fin]
  rw [← Finset.prod_subset (subset_univ (univ.image ψ))]
  · rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro c hc
    have h2 := hψ c
    have h1 : 0 < (univ.filter fun i => ψ i = c).card := by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hc
      exact Finset.card_pos.2 ⟨i, by simp [hi]⟩
    rw [Fintype.card_subtype]
    interval_cases (univ.filter fun i => ψ i = c).card <;> rfl
  · intro c _ hc
    have : Fintype.card {i // ψ i = c} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨i, hi⟩ => hc (Finset.mem_image.2 ⟨i, mem_univ _, hi⟩)⟩
    rw [this]; rfl

/-- Injective lifts of a column map `ψ` to the doubled columns: `2 ^ |img ψ|` of them. -/
private lemma card_lifts (m : ℕ) (S : Finset (Fin (2 * m))) (h : Fin (2 * m) → ℕ)
    (ψ : (supp h) → Fin (2 * m)) (hψ : ψ ∈ (Adm h).filter (fun ψ => img ψ ⊆ S)) :
    ((univ.filter fun g : (supp h) → ({j // j ∈ S} × Fin 2) => Function.Injective g).filter
      fun g => (fun a => ((g a).1 : Fin (2 * m))) = ψ).card = 2 ^ (img ψ).card := by
  classical
  rw [Finset.mem_filter, Adm, Finset.mem_filter] at hψ
  obtain ⟨⟨-, hadm⟩, hsub⟩ := hψ
  have hS : ∀ a, ψ a ∈ S := fun a => hsub (Finset.mem_image_of_mem ψ (mem_univ a))
  rw [img, ← card_fiber_inj ψ hadm]
  refine Finset.card_nbij' (fun g a => (g a).2) (fun b a => (⟨ψ a, hS a⟩, b a)) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, mem_univ, true_and] at hg ⊢
    obtain ⟨hinj, hg⟩ := hg
    intro i j hij hb
    apply hinj
    refine Prod.ext (Subtype.ext ?_) hb
    rw [congrFun hg i, congrFun hg j, hij]
  · intro b hb
    simp only [Finset.mem_coe, Finset.mem_filter, mem_univ, true_and] at hb ⊢
    refine ⟨fun i j hij => ?_, trivial⟩
    have h1 := congrArg (fun x => ((x.1 : Fin (2 * m)))) hij
    have h2 := congrArg Prod.snd hij
    exact hb i j h1 h2
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, mem_univ, true_and] at hg
    funext a
    exact Prod.ext (Subtype.ext (congrFun hg.2 a).symm) rfl
  · intro b _
    rfl

/-- **C1** -/
theorem N_eq_sum_Adm (m : ℕ) (S : Finset (Fin (2 * m))) (hS : S.card = m)
    (h : Fin (2 * m) → ℕ) :
    N S h = ∑ ψ ∈ (Adm h).filter (fun ψ => img ψ ⊆ S),
      (2 : ℤ) ^ (img ψ).card * ((2 * m - (supp h).card).factorial : ℤ) * wt h ψ := by
  classical
  set β := {j // j ∈ S} × Fin 2
  set Ψ : ((supp h) → β) → ((supp h) → Fin (2 * m)) := fun g a => ((g a).1 : Fin (2 * m)) with hΨ
  set Inj := univ.filter fun g : (supp h) → β => Function.Injective g with hInj
  set T := (Adm h).filter (fun ψ => img ψ ⊆ S) with hT
  have hcard : Fintype.card (Fin (2 * m)) = Fintype.card β := by
    simp [β, hS, mul_comm]
  -- the product only sees the labelled rows
  have hprod : ∀ e : Fin (2 * m) ≃ β,
      ∏ i, ((((e i).1 : Fin (2 * m)) : ℕ).choose (h i) : ℤ) = wt h (Ψ fun a => e a) := by
    intro e
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i => h i ≠ 0)]
    rw [Finset.prod_eq_one (s := univ.filter fun i => ¬ h i ≠ 0)
      (fun i hi => by simp only [Finset.mem_filter, ne_eq, not_not] at hi; simp [hi.2]), mul_one]
    unfold wt
    rw [← Finset.prod_coe_sort]
    rfl
  -- restrictions of bijections are injective
  have hmaps1 : ∀ e ∈ (univ : Finset (Fin (2 * m) ≃ β)), (fun a : supp h => e a) ∈ Inj := by
    intro e _
    simp only [hInj, Finset.mem_filter, mem_univ, true_and]
    intro a b hab
    exact Subtype.ext (e.injective hab)
  -- injective maps give admissible column maps inside `S`
  have hmaps2 : ∀ g ∈ Inj, Ψ g ∈ T := by
    intro g hg
    simp only [hInj, Finset.mem_filter, mem_univ, true_and] at hg
    simp only [hT, Adm, Finset.mem_filter, mem_univ, true_and]
    refine ⟨fun c => ?_, ?_⟩
    · calc (univ.filter fun i => Ψ g i = c).card ≤ (univ : Finset (Fin 2)).card := by
            refine Finset.card_le_card_of_injOn (fun i => (g i).2) (fun i _ => mem_univ _) ?_
            intro i hi j hj hij
            simp only [Finset.mem_coe, Finset.mem_filter, mem_univ, true_and] at hi hj
            apply hg
            exact Prod.ext (Subtype.ext (by simp only [hΨ] at hi hj; rw [hi, hj])) hij
        _ = 2 := by simp
    · intro c hc
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc
      exact (g a).1.2
  have step1 : N S h = ∑ g ∈ Inj, ((2 * m - (supp h).card).factorial : ℤ) * wt h (Ψ g) := by
    unfold N
    rw [Finset.sum_congr rfl (fun e _ => hprod e)]
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps1 (fun g => wt h (Ψ g))]
    apply Finset.sum_congr rfl
    intro g hg
    simp only [hInj, Finset.mem_filter, mem_univ, true_and] at hg
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 2
    have := card_extend (supp h) g hg hcard
    rw [Fintype.card_fin] at this
    rw [← this]
    congr 1
    ext e
    simp [funext_iff]
  rw [step1, ← Finset.sum_fiberwise_of_maps_to' hmaps2
    (fun ψ => ((2 * m - (supp h).card).factorial : ℤ) * wt h ψ)]
  apply Finset.sum_congr rfl
  intro ψ hψ
  rw [Finset.sum_const, nsmul_eq_mul, card_lifts m S h ψ hψ]
  push_cast
  ring

/-- **C1'** (special case `h = 0`, from C1 or directly: every bijection counts 1). -/
theorem N_zero (m : ℕ) (S : Finset (Fin (2 * m))) (hS : S.card = m) :
    N S (fun _ => 0) = ((2 * m).factorial : ℤ) := by
  have hcard : Fintype.card (Fin (2 * m)) = Fintype.card ({j // j ∈ S} × Fin 2) := by
    simp [hS, mul_comm]
  unfold N
  simp only [Nat.choose_zero_right, Nat.cast_one, prod_const_one, sum_const, card_univ,
    nsmul_eq_mul, mul_one]
  rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard), Fintype.card_fin]

end KrawDev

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


private lemma count_halves {n : ℕ} (m : ℕ) (I J : Finset (Fin n)) :
    (((univ : Finset (Finset (Fin n))).filter (fun S => S.card = m)).filter
        (fun S => I ⊆ S ∧ J ⊆ Sᶜ)).card =
      if Disjoint I J ∧ I.card ≤ m then (n - I.card - J.card).choose (m - I.card) else 0 := by
  split_ifs with hc
  · obtain ⟨hd, hI⟩ := hc
    have hU : ((I ∪ J)ᶜ).card = n - I.card - J.card := by
      rw [card_compl, card_union_of_disjoint hd, Fintype.card_fin]; omega
    rw [← hU, ← card_powersetCard]
    refine card_bij' (fun S _ => S \ I) (fun T _ => T ∪ I) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS
      obtain ⟨hcard, hIS, hJS⟩ := hS
      rw [mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [mem_sdiff] at hx
        rw [mem_compl, mem_union, not_or]
        refine ⟨hx.2, fun hxJ => ?_⟩
        have := hJS hxJ
        rw [mem_compl] at this
        exact this hx.1
      · rw [card_sdiff_of_subset hIS, hcard]
    · intro T hT
      rw [mem_powersetCard] at hT
      obtain ⟨hTsub, hTcard⟩ := hT
      have hTI : Disjoint T I := by
        rw [disjoint_left]; intro x hx hxI
        have := hTsub hx; rw [mem_compl, mem_union] at this; exact this (Or.inl hxI)
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, subset_union_right, ?_⟩
      · rw [card_union_of_disjoint hTI, hTcard]; omega
      · intro x hxJ
        rw [mem_compl, mem_union, not_or]
        refine ⟨fun hxT => ?_, fun hxI => ?_⟩
        · have := hTsub hxT; rw [mem_compl, mem_union] at this; exact this (Or.inr hxJ)
        · exact disjoint_left.mp hd hxI hxJ
    · intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS
      exact sdiff_union_of_subset hS.2.1
    · intro T hT
      rw [mem_powersetCard] at hT
      have hTI : Disjoint T I := by
        rw [disjoint_left]; intro x hx hxI
        have := hT.1 hx; rw [mem_compl, mem_union] at this; exact this (Or.inl hxI)
      exact union_sdiff_cancel_right hTI
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro S hS ⟨hIS, hJS⟩
    simp only [mem_filter, mem_univ, true_and] at hS
    apply hc
    refine ⟨?_, ?_⟩
    · rw [disjoint_left]; intro x hxI hxJ
      have := hJS hxJ; rw [mem_compl] at this; exact this (hIS hxI)
    · rw [← hS]; exact card_le_card hIS

/-- **C2** -/
theorem sum_halves_eq {m : ℕ} {α β : Type*} (X : Finset α) (Y : Finset β)
    (I : α → Finset (Fin (2 * m))) (J : β → Finset (Fin (2 * m))) (a : α → ℤ) (b : β → ℤ) :
    ∑ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
        (∑ x ∈ X.filter (fun x => I x ⊆ S), a x) * (∑ y ∈ Y.filter (fun y => J y ⊆ Sᶜ), b y) =
      ∑ x ∈ X, ∑ y ∈ Y,
        if Disjoint (I x) (J y) ∧ (I x).card ≤ m ∧ (J y).card ≤ m then
          a x * b y * (((2 * m - (I x).card - (J y).card).choose (m - (I x).card) : ℕ) : ℤ)
        else 0 := by
  set F := (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m)
  calc _ = ∑ S ∈ F, ∑ x ∈ X, ∑ y ∈ Y,
        if I x ⊆ S ∧ J y ⊆ Sᶜ then a x * b y else 0 := by
        apply sum_congr rfl; intro S _
        rw [sum_filter, sum_filter, sum_mul_sum]
        apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
        by_cases h1 : I x ⊆ S <;> by_cases h2 : J y ⊆ Sᶜ <;> simp [h1, h2]
    _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ S ∈ F,
        if I x ⊆ S ∧ J y ⊆ Sᶜ then a x * b y else 0 := by
        rw [sum_comm]; apply sum_congr rfl; intro x _; rw [sum_comm]
    _ = ∑ x ∈ X, ∑ y ∈ Y, a x * b y *
        ((F.filter (fun S => I x ⊆ S ∧ J y ⊆ Sᶜ)).card : ℤ) := by
        apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by
        apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
        rw [count_halves]
        by_cases hd : Disjoint (I x) (J y)
        · have hU := card_union_of_disjoint hd
          have hle : (I x ∪ J y).card ≤ 2 * m := by
            simpa using card_le_univ (I x ∪ J y)
          by_cases hI : (I x).card ≤ m
          · by_cases hJ : (J y).card ≤ m
            · simp [hd, hI, hJ]
            · rw [if_pos ⟨hd, hI⟩, if_neg (by tauto), Nat.choose_eq_zero_of_lt (by omega)]
              simp
          · simp [hd, hI]
        · simp [hd]

end KrawDev

/-!
# V. 2-adic valuation facts (pure number theory, independent of the matrix)

Family: `m = 2 ^ b - 1` (`b ≥ 1`), so `2m = 2^(b+1) - 2` and `μ = 4m - 1 = 2^(b+2) - 5`.
Useful Mathlib: `Nat.sub_one_mul_padicValNat_factorial` (Legendre: `v2(n!) = n - s2 n`),
`padicValNat_choose` / `padicValNat_choose'` (Kummer, carries), `Nat.digits` lemmas,
`padicValNat.mul`, `padicValNat.div_of_dvd`.
-/

namespace KrawDev

open Finset


/-- **V0** Legendre in the form used below. -/
theorem padicValNat_two_factorial (n : ℕ) : padicValNat 2 n.factorial + s2 n = n := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  have h2 := Nat.digit_sum_le 2 n
  simp only [s2]
  omega

private theorem s2_two_mul_add (a r : ℕ) (hr : r < 2) : s2 (r + 2 * a) = r + s2 a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · interval_cases r <;> simp [s2]
  · unfold s2
    rw [Nat.digits_add 2 (by norm_num) r a hr (Or.inr ha.ne'), List.sum_cons]

private theorem s2_two_mul (a : ℕ) : s2 (2 * a) = s2 a := by
  simpa using s2_two_mul_add a 0 (by norm_num)

private theorem s2_compl (N x : ℕ) (hx : x < 2 ^ N) : s2 (2 ^ N - 1 - x) + s2 x = N := by
  induction N generalizing x with
  | zero => simp at hx; subst hx; simp [s2]
  | succ N ih =>
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ∧ x = r + 2 * q := ⟨x / 2, x % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    have hq : q < 2 ^ N := by
      rw [pow_succ] at hx; omega
    have e2 : 2 ^ (N + 1) - 1 - (r + 2 * q) = (1 - r) + 2 * (2 ^ N - 1 - q) := by
      rw [pow_succ]; omega
    rw [e2, s2_two_mul_add _ _ (by omega), s2_two_mul_add _ _ hr]
    have := ih _ hq
    omega

private theorem s2_pos (n : ℕ) (hn : 0 < n) : 1 ≤ s2 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have e1 : n = n % 2 + 2 * (n / 2) := by omega
    rw [e1, s2_two_mul_add _ _ (Nat.mod_lt _ (by norm_num))]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have := ih (n / 2) (by omega) (by omega); omega
    · omega

/-- **V0'** `v2 C(2m, m) = s2 m` (any `m`). -/
theorem padicValNat_centralBinom (m : ℕ) : padicValNat 2 ((2 * m).choose m) = s2 m := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
  have e : 2 * m - m = m := by omega
  rw [e] at hfac
  have hC : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hv := congrArg (padicValNat 2) hfac
  rw [padicValNat.mul (by positivity) (Nat.factorial_ne_zero _),
    padicValNat.mul hC (Nat.factorial_ne_zero _)] at hv
  have h1 := padicValNat_two_factorial m
  have h2 := padicValNat_two_factorial (2 * m)
  rw [s2_two_mul] at h2
  omega

private theorem key_ineq (k : ℕ) (hk : 1 ≤ k) : s2 k + 3 ≤ k + k % 2 + s2 (k + 4) := by
  have h4 := s2_pos (k + 4) (by omega)
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  · norm_num [s2]
  · norm_num [s2]
  · have e1 : k = k % 2 + 2 * (k / 2) := by omega
    have hs : s2 k = k % 2 + s2 (k / 2) := by
      conv_lhs => rw [e1]
      exact s2_two_mul_add _ _ (Nat.mod_lt _ (by norm_num))
    have hle := Nat.digit_sum_le 2 (k / 2)
    change s2 (k / 2) ≤ k / 2 at hle
    rcases (show k / 2 = 1 ∨ 2 ≤ k / 2 by omega) with h1 | h1
    · have : k = 3 := by omega
      subst this; norm_num [s2]
    · omega

/-- **V1a** Weights: `μ = 2^(b+2) - 5` has a single zero bit below its top (bit 2), so every
carry chain in `k + (μ - k)` starts at bit 2 and runs over set bits of `k`; `L` carries force
`k ≥ 2^(L+2) - 4`. Hence `v2 C(μ, k) ≤ k - 2 + (k % 2)` for `1 ≤ k ≤ μ`. -/
theorem weight_bound (b : ℕ) (hb : 1 ≤ b) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ (b + 2) - 5) :
    padicValNat 2 ((2 ^ (b + 2) - 5).choose k) + 2 ≤ k + k % 2 := by
  set μ := 2 ^ (b + 2) - 5 with hμ
  have hP : 8 ≤ 2 ^ (b + 2) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hfac := Nat.choose_mul_factorial_mul_factorial hk
  have hC : μ.choose k ≠ 0 := (Nat.choose_pos hk).ne'
  have hv := congrArg (padicValNat 2) hfac
  rw [padicValNat.mul (by positivity) (Nat.factorial_ne_zero _),
    padicValNat.mul hC (Nat.factorial_ne_zero _)] at hv
  have h1 := padicValNat_two_factorial k
  have h2 := padicValNat_two_factorial (μ - k)
  have h3 := padicValNat_two_factorial μ
  have c1 := s2_compl (b + 2) 4 (by omega)
  have c2 := s2_compl (b + 2) (k + 4) (by omega)
  have e1 : 2 ^ (b + 2) - 1 - 4 = μ := by omega
  have e2 : 2 ^ (b + 2) - 1 - (k + 4) = μ - k := by omega
  rw [e1] at c1
  rw [e2] at c2
  have s4 : s2 4 = 1 := by norm_num [s2]
  have := key_ineq k hk1
  omega

/-- **V1b** An odd number of elements out of an even set: `C(2r, k)` is even for odd `k`
(`k * C(2r, k) = 2r * C(2r-1, k-1)`). -/
theorem two_dvd_choose_even_odd (r k : ℕ) (hk : k % 2 = 1) : 2 ∣ (2 * r).choose k := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero 2
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := Nat.add_one_mul_choose_eq (2 * r - 1) j
  have e : 2 * r - 1 + 1 = 2 * r := by omega
  rw [e] at h
  have hd : 2 ∣ (2 * r).choose (j + 1) * (j + 1) := by
    rw [← h]; exact Dvd.dvd.mul_right (dvd_mul_right 2 r) _
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hd with h' | h'
  · exact h'
  · omega

private theorem v2_pow_sub (N x : ℕ) (hx0 : 0 < x) (hx : x < 2 ^ N) :
    padicValNat 2 (2 ^ N - x) = padicValNat 2 x := by
  obtain ⟨v, y, hy, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx0.ne'
  have hvN : v < N := by
    by_contra hc
    have : 2 ^ N ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ v ≤ 2 ^ v * y := Nat.le_mul_of_pos_right _ hy.pos
    omega
  have hsplit : 2 ^ N = 2 ^ v * 2 ^ (N - v) := by rw [← pow_add]; congr 1; omega
  have hlt : y < 2 ^ (N - v) := by
    rw [hsplit] at hx; exact Nat.lt_of_mul_lt_mul_left hx
  have he : 2 ^ N - 2 ^ v * y = 2 ^ v * (2 ^ (N - v) - y) := by
    rw [hsplit, Nat.mul_sub]
  have hodd : Odd (2 ^ (N - v) - y) := by
    have hev : Even (2 ^ (N - v)) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    exact Nat.Even.sub_odd hlt.le hev hy
  rw [he, padicValNat.mul (by positivity) (by omega), padicValNat.mul (by positivity) hy.pos.ne',
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by have := Nat.odd_iff.mp hodd; omega),
    padicValNat.eq_zero_of_not_dvd (by have := Nat.odd_iff.mp hy; omega)]

/-- **V2** Falling factorial: `2m - i = 2^(b+1) - (i + 2)` with `i + 2 < 2^(b+1)`, so
`v2((2m)_p) = v2((p+1)!)`. -/
theorem falling_factorial_val (b : ℕ) (p : ℕ) (hp : p ≤ 2 * (2 ^ b - 1)) :
    padicValNat 2 ((2 * (2 ^ b - 1)).factorial) =
      padicValNat 2 ((2 * (2 ^ b - 1) - p).factorial) + padicValNat 2 ((p + 1).factorial) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [ih (by omega)]
    have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have e : 2 * (2 ^ b - 1) - p = (2 * (2 ^ b - 1) - (p + 1)) + 1 := by omega
    rw [e, Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
      show p + 1 + 1 = p + 2 by rfl, Nat.factorial_succ (p + 1),
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    have e2 : 2 * (2 ^ b - 1) - (p + 1) + 1 = 2 ^ (b + 1) - (p + 2) := by rw [pow_succ]; omega
    have hv := v2_pow_sub (b + 1) (p + 2) (by omega) (by rw [pow_succ]; omega)
    have hv' : padicValNat 2 (p + 1 + 1) = padicValNat 2 (p + 2) := rfl
    rw [e2]
    omega

/-- **V3** Binomial for `m = 2^b - 1` (all ones): with `m - j` the bitwise complement of `j`,
Kummer gives `v2 C(2m - j - j', m - j) = s2 m - 1 + s2 (j + j' + 1) - s2 j - s2 j'`. -/
theorem binom_val (b j j' : ℕ) (hj : j ≤ 2 ^ b - 1) (hj' : j' ≤ 2 ^ b - 1) :
    padicValNat 2 ((2 * (2 ^ b - 1) - j - j').choose (2 ^ b - 1 - j)) + s2 j + s2 j' + 1 =
      s2 (2 ^ b - 1) + s2 (j + j' + 1) := by
  have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * (2 ^ b - 1) - j - j' := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 2 ^ b - 1 - j := ⟨_, rfl⟩
  rw [← hn, ← hk]
  have hkn : k ≤ n := by omega
  have hfac := Nat.choose_mul_factorial_mul_factorial hkn
  have hC : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
  have hv := congrArg (padicValNat 2) hfac
  rw [padicValNat.mul (by positivity) (Nat.factorial_ne_zero _),
    padicValNat.mul hC (Nat.factorial_ne_zero _)] at hv
  have hnk : n - k = 2 ^ b - 1 - j' := by omega
  rw [hnk] at hv
  have h1 := padicValNat_two_factorial k
  have h2 := padicValNat_two_factorial (2 ^ b - 1 - j')
  have h3 := padicValNat_two_factorial n
  have c0 := s2_compl b 0 (by omega)
  have c1 := s2_compl b j (by omega)
  have c2 := s2_compl b j' (by omega)
  have c3 := s2_compl (b + 1) (j + j' + 1) (by rw [pow_succ]; omega)
  have e3 : 2 ^ (b + 1) - 1 - (j + j' + 1) = n := by rw [pow_succ]; omega
  rw [e3] at c3
  rw [← hk] at c1
  simp only [Nat.sub_zero] at c0
  have s0 : s2 0 = 0 := by simp [s2]
  omega

end KrawDev

/-!
# R. Row factors

`Rn (4m) (2i) k = (-2)^k C(μ - k, 2i - k)` and `C(μ, k) C(μ - k, 2i - k) = C(μ, 2i) C(2i, k)`
(`Nat.choose_mul`). So `v2 Rn = k + v2 C(μ,2i) + v2 C(2i,k) - v2 C(μ,k)`
`≥ v2 C(μ,2i) + (k - v2 C(μ,k)) + (k % 2) ≥ v2 C(μ,2i) + 2` by **V1a**, **V1b**.
-/

namespace KrawDev

open Finset

/-- **R0** -/
theorem Rn_zero (n i : ℕ) : Rn n i 0 = (((n - 1).choose i : ℕ) : ℤ) := by
  simp [Rn]

/-- **R1** One labelled row gains two powers of 2 over the baseline `C(μ, 2i)`. -/
theorem Rn_dvd (b : ℕ) (hb : 1 ≤ b) (i k : ℕ) (hi : i < 2 * (2 ^ b - 1)) (hk : 1 ≤ k) :
    (2 : ℤ) ^ (padicValNat 2 ((4 * (2 ^ b - 1) - 1).choose (2 * i)) + 2) ∣
      Rn (4 * (2 ^ b - 1)) (2 * i) k := by
  unfold Rn
  split_ifs with hki
  swap
  · exact dvd_zero _
  have hP : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have hμ : 4 * (2 ^ b - 1) - 1 = 2 ^ (b + 2) - 5 := by
    rw [pow_add]; omega
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = 4 * (2 ^ b - 1) - 1 := ⟨_, rfl⟩
  rw [← hμdef]
  rw [← hμdef] at hμ
  have h2i : 2 * i ≤ μ := by omega
  have hkμ : k ≤ μ := le_trans hki h2i
  -- valuations
  have hcm := Nat.choose_mul (n := μ) (k := 2 * i) (s := k) hki
  have hA : μ.choose (2 * i) ≠ 0 := (Nat.choose_pos h2i).ne'
  have hB : (2 * i).choose k ≠ 0 := (Nat.choose_pos hki).ne'
  have hC : μ.choose k ≠ 0 := (Nat.choose_pos hkμ).ne'
  have hD : (μ - k).choose (2 * i - k) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hv := congrArg (padicValNat 2) hcm
  rw [padicValNat.mul hA hB, padicValNat.mul hC hD] at hv
  have hw := weight_bound b hb k hk (by omega)
  rw [← hμ] at hw
  have hodd : k % 2 ≤ padicValNat 2 ((2 * i).choose k) := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · omega
    · rw [h]; exact one_le_padicValNat_of_dvd hB (two_dvd_choose_even_odd i k h)
  have hle : padicValNat 2 (μ.choose (2 * i)) + 2 ≤ k + padicValNat 2 ((μ - k).choose (2 * i - k)) := by
    omega
  have hnat : 2 ^ (padicValNat 2 (μ.choose (2 * i)) + 2) ∣ 2 ^ k * (μ - k).choose (2 * i - k) := by
    refine dvd_trans (pow_dvd_pow 2 hle) ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ pow_padicValNat_dvd
  have hint : (2 : ℤ) ^ (padicValNat 2 (μ.choose (2 * i)) + 2) ∣
      (2 : ℤ) ^ k * (((μ - k).choose (2 * i - k) : ℕ) : ℤ) := by
    exact_mod_cast Int.natCast_dvd_natCast.mpr hnat
  have hneg : (-2 : ℤ) ^ k = (-1) ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [hneg, mul_assoc]
  exact dvd_mul_of_dvd_right hint _

/-- **R2** Product over the rows (from R0, R1 and `Finset.prod` divisibility). -/
theorem prod_Rn_dvd (b : ℕ) (hb : 1 ≤ b) (h : Fin (2 * (2 ^ b - 1)) → ℕ) :
    (2 : ℤ) ^ ((∑ i : Fin (2 * (2 ^ b - 1)),
        padicValNat 2 ((4 * (2 ^ b - 1) - 1).choose (2 * i.val))) + 2 * (supp h).card) ∣
      ∏ i : Fin (2 * (2 ^ b - 1)), Rn (4 * (2 ^ b - 1)) (2 * i.val) (h i) := by
  have hcard : (supp h).card = ∑ i : Fin (2 * (2 ^ b - 1)), if h i ≠ 0 then 1 else 0 := by
    simp [supp, Finset.card_filter]
  have hexp : (∑ i : Fin (2 * (2 ^ b - 1)),
        padicValNat 2 ((4 * (2 ^ b - 1) - 1).choose (2 * i.val))) + 2 * (supp h).card =
      ∑ i : Fin (2 * (2 ^ b - 1)), (padicValNat 2 ((4 * (2 ^ b - 1) - 1).choose (2 * i.val)) +
        2 * (if h i ≠ 0 then 1 else 0)) := by
    rw [hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hexp, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  by_cases hi : h i = 0
  · simp only [hi, ne_eq, not_true_eq_false, if_false, mul_zero, add_zero, Rn_zero]
    exact_mod_cast Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
  · simp only [hi, ne_eq, not_false_eq_true, if_true, mul_one]
    exact Rn_dvd b hb i.val (h i) i.isLt (Nat.one_le_iff_ne_zero.mpr hi)

end KrawDev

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

private lemma s2_pos_ne {n : ℕ} (h : n ≠ 0) : 0 < s2 n := by
  unfold s2
  have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h
  have h1 := Nat.getLast_digit_ne_zero 2 h
  have h2 : (Nat.digits 2 n).getLast hne ∈ Nat.digits 2 n := List.getLast_mem hne
  have := List.le_sum_of_mem h2
  omega

private lemma two_pow_val_dvd (n : ℕ) : ∃ k : ℤ, (n : ℤ) = 2 ^ padicValNat 2 n * k := by
  obtain ⟨k, hk⟩ := (pow_padicValNat_dvd : 2 ^ padicValNat 2 n ∣ n)
  exact ⟨k, by exact_mod_cast hk⟩

private theorem col_bound_aux (b m : ℕ) (hm : 2 ^ b - 1 = m) (h g : Fin (2 * m) → ℕ)
    (hne : (supp h).Nonempty ∨ (supp g).Nonempty) :
    (2 : ℤ) ^ (2 * padicValNat 2 ((2 * m).factorial) + s2 m + 1) ∣
      (2 : ℤ) ^ (2 * (supp h).card + 2 * (supp g).card) *
        ∑ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
          N S h * N Sᶜ g := by
  set p := (supp h).card with hp
  set p' := (supp g).card with hp'
  have hpm : p ≤ 2 * m := by simpa using card_le_univ (supp h)
  have hpm' : p' ≤ 2 * m := by simpa using card_le_univ (supp g)
  have hrw : ∑ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
      N S h * N Sᶜ g =
      ∑ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
        (∑ ψ ∈ (Adm h).filter (fun ψ => img ψ ⊆ S),
          (2 : ℤ) ^ (img ψ).card * ((2 * m - p).factorial : ℤ) * wt h ψ) *
        (∑ φ ∈ (Adm g).filter (fun φ => img φ ⊆ Sᶜ),
          (2 : ℤ) ^ (img φ).card * ((2 * m - p').factorial : ℤ) * wt g φ) := by
    apply sum_congr rfl
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    have hSc : Sᶜ.card = m := by rw [card_compl, Fintype.card_fin]; omega
    rw [N_eq_sum_Adm m S hS h, N_eq_sum_Adm m Sᶜ hSc g]
  rw [hrw, sum_halves_eq (Adm h) (Adm g) (fun ψ => img ψ) (fun φ => img φ)
    (fun ψ => (2 : ℤ) ^ (img ψ).card * ((2 * m - p).factorial : ℤ) * wt h ψ)
    (fun φ => (2 : ℤ) ^ (img φ).card * ((2 * m - p').factorial : ℤ) * wt g φ)]
  rw [mul_sum]
  apply dvd_sum
  intro ψ hψ
  rw [mul_sum]
  apply dvd_sum
  intro φ hφ
  split_ifs with hc
  swap
  · simp
  obtain ⟨_, hjm, hjm'⟩ := hc
  set j := (img ψ).card with hj
  set j' := (img φ).card with hj'
  -- facts
  have hV2 := falling_factorial_val b p (by omega)
  have hV2' := falling_factorial_val b p' (by omega)
  have hV0 := padicValNat_two_factorial (p + 1)
  have hV0' := padicValNat_two_factorial (p' + 1)
  have hVj := padicValNat_two_factorial j
  have hVj' := padicValNat_two_factorial j'
  have hV3 := binom_val b j j' (by omega) (by omega)
  rw [hm] at hV2 hV2' hV3
  have hs1 := s2_pos_ne (n := p + 1) (by omega)
  have hs2 := s2_pos_ne (n := p' + 1) (by omega)
  have hs3 := s2_pos_ne (n := j + j' + 1) (by omega)
  have hpos : 1 ≤ p ∨ 1 ≤ p' := by
    rcases hne with hne | hne
    · left; exact card_pos.mpr hne
    · right; exact card_pos.mpr hne
  obtain ⟨k1, hk1⟩ := two_pow_val_dvd (2 * m - p).factorial
  obtain ⟨k2, hk2⟩ := two_pow_val_dvd (2 * m - p').factorial
  obtain ⟨k3, hk3⟩ := two_pow_val_dvd ((2 * m - j - j').choose (m - j))
  rw [hk1, hk2, hk3]
  set e1 := padicValNat 2 (2 * m - p).factorial
  set e2 := padicValNat 2 (2 * m - p').factorial
  set e3 := padicValNat 2 ((2 * m - j - j').choose (m - j))
  have hle : 2 * padicValNat 2 ((2 * m).factorial) + s2 m + 1 ≤
      2 * p + 2 * p' + j + j' + e1 + e2 + e3 := by
    rcases hpos with hpos | hpos <;> omega
  have : (2 : ℤ) ^ (2 * p + 2 * p') * ((2 : ℤ) ^ j * (2 ^ e1 * k1) * wt h ψ *
      ((2 : ℤ) ^ j' * (2 ^ e2 * k2) * wt g φ) * (2 ^ e3 * k3)) =
      (2 : ℤ) ^ (2 * p + 2 * p' + j + j' + e1 + e2 + e3) * (k1 * wt h ψ * k2 * wt g φ * k3) := by
    simp only [pow_add]; ring
  rw [this]
  exact Dvd.dvd.mul_right (pow_dvd_pow 2 hle) _

/-- **K** -/
theorem col_bound (b : ℕ) (hb : 1 ≤ b) (h g : Fin (2 * (2 ^ b - 1)) → ℕ)
    (hne : (supp h).Nonempty ∨ (supp g).Nonempty) :
    (2 : ℤ) ^ (2 * padicValNat 2 ((2 * (2 ^ b - 1)).factorial) + s2 (2 ^ b - 1) + 1) ∣
      (2 : ℤ) ^ (2 * (supp h).card + 2 * (supp g).card) *
        ∑ S ∈ (univ : Finset (Finset (Fin (2 * (2 ^ b - 1))))).filter
            (fun S => S.card = 2 ^ b - 1),
          N S h * N Sᶜ g := by
  have _ := hb
  exact col_bound_aux b _ rfl h g hne

end KrawDev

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
  have hterm : ∀ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
      N S (fun _ => 0) * N Sᶜ (fun _ => 0) = ((2 * m).factorial : ℤ) ^ 2 := by
    intro S hS
    rw [mem_filter] at hS
    have hc : Sᶜ.card = m := by rw [Finset.card_compl, hS.2]; simp; omega
    rw [N_zero m S hS.2, N_zero m Sᶜ hc]; ring
  rw [sum_congr rfl hterm, sum_const, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma padicValNat_prod_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat 2 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat 2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha,
      padicValNat.mul (hf a (mem_insert_self _ _))
        (prod_ne_zero_iff.mpr fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

/-- **M** The family theorem. -/
theorem permanent_ne_zero_family (b : ℕ) (hb : 1 ≤ b) :
    (OMA.S_oeis_a397445.krawtchouk (4 * (2 ^ b - 1))).permanent ≠ 0 := by
  set m := 2 ^ b - 1 with hm
  have hm1 : 1 ≤ m := by
    have := Nat.one_lt_two_pow (show b ≠ 0 by omega); omega
  obtain ⟨f, hper, hf⟩ := OMA.R_oeis_a397445_R1_H1_R1.paired_blocks_cert m
  set A : (Fin (2 * m) → Fin (4 * m)) → ℤ :=
    fun h => ∏ i : Fin (2 * m), Rn (4 * m) (2 * i.val) (h i).val with hA
  set F := (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m) with hF
  have hcompl : ∀ S ∈ F, Sᶜ.card = m := by
    intro S hS; rw [hF, mem_filter] at hS
    rw [Finset.card_compl, hS.2]; simp; omega
  have hfS : ∀ S : Finset (Fin (2 * m)), S.card = m →
      f S = ∑ h : Fin (2 * m) → Fin (4 * m), A h * N S (fun i => (h i).val) := by
    intro S hS
    have hc : Fintype.card ({j // j ∈ S} × Fin 2) = Fintype.card (Fin (2 * m)) := by
      simp [hS]; ring
    rw [hf S hS (Fintype.equivOfCardEq hc), half_block_eq_sum m S]
  set T : (Fin (2 * m) → Fin (4 * m)) → (Fin (2 * m) → Fin (4 * m)) → ℤ :=
    fun h g => A h * A g * ∑ S ∈ F, N S (fun i => (h i).val) * N Sᶜ (fun i => (g i).val) with hT
  have hsum : ∑ S ∈ F, f S * f Sᶜ = ∑ h, ∑ g, T h g := by
    have h1 : ∀ S ∈ F, f S * f Sᶜ = ∑ h, ∑ g,
        (A h * N S (fun i => (h i).val)) * (A g * N Sᶜ (fun i => (g i).val)) := by
      intro S hS
      rw [hfS S (mem_filter.mp hS).2, hfS Sᶜ (hcompl S hS), sum_mul_sum]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    simp only [hT, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    ring
  set z : Fin (2 * m) → Fin (4 * m) := fun _ => ⟨0, by omega⟩ with hz
  set vC := ∑ i : Fin (2 * m), padicValNat 2 ((4 * m - 1).choose (2 * i.val)) with hvC
  set V := 2 * vC + (2 * padicValNat 2 ((2 * m).factorial) + s2 m) with hV
  -- every term other than (z, z) is divisible by 2^(V+1)
  have hrest : ∀ x ∈ (univ ×ˢ univ).erase (z, z), (2 : ℤ) ^ (V + 1) ∣ T x.1 x.2 := by
    rintro ⟨h, g⟩ hx
    have hne : (supp fun i => (h i).val).Nonempty ∨ (supp fun i => (g i).val).Nonempty := by
      have : h ≠ z ∨ g ≠ z := by
        by_contra hc; push_neg at hc; exact (mem_erase.mp hx).1 (by rw [hc.1, hc.2])
      rcases this with hh | hg
      · left
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hh
        exact ⟨i, by simp [supp, hz] at hi ⊢; exact fun h0 => hi (Fin.ext h0)⟩
      · right
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
        exact ⟨i, by simp [supp, hz] at hi ⊢; exact fun h0 => hi (Fin.ext h0)⟩
    obtain ⟨u, hu⟩ := prod_Rn_dvd b hb (fun i => (h i).val)
    obtain ⟨v, hv⟩ := prod_Rn_dvd b hb (fun i => (g i).val)
    obtain ⟨w, hw⟩ := col_bound b hb (fun i => (h i).val) (fun i => (g i).val) hne
    refine ⟨u * v * w, ?_⟩
    have e1 : A h = 2 ^ (vC + 2 * (supp fun i => (h i).val).card) * u := hu
    have e2 : A g = 2 ^ (vC + 2 * (supp fun i => (g i).val).card) * v := hv
    simp only [hT]
    rw [e1, e2]
    have e3 := hw
    calc (2 : ℤ) ^ (vC + 2 * (supp fun i => (h i).val).card) * u *
          (2 ^ (vC + 2 * (supp fun i => (g i).val).card) * v) *
          ∑ S ∈ F, N S (fun i => (h i).val) * N Sᶜ (fun i => (g i).val)
        = 2 ^ vC * 2 ^ vC * u * v * (2 ^ (2 * (supp fun i => (h i).val).card +
            2 * (supp fun i => (g i).val).card) *
          ∑ S ∈ F, N S (fun i => (h i).val) * N Sᶜ (fun i => (g i).val)) := by ring
      _ = _ := by rw [e3]; rw [hV]; ring
  -- the leading term
  set X : ℕ := (∏ i : Fin (2 * m), (4 * m - 1).choose (2 * i.val)) ^ 2 * (2 * m).choose m *
    ((2 * m).factorial) ^ 2 with hX
  have hAz : A z = ∏ i : Fin (2 * m), (((4 * m - 1).choose (2 * i.val) : ℕ) : ℤ) := by
    simp only [hA, hz]
    refine prod_congr rfl fun i _ => ?_
    rw [Rn_zero]
  have hlead : T z z = (X : ℤ) := by
    simp only [hT]
    rw [hAz]
    have := lead_sum m
    simp only [hz] at this ⊢
    rw [this, hX]; push_cast; ring
  have hCne : ∀ i ∈ (univ : Finset (Fin (2 * m))), (4 * m - 1).choose (2 * i.val) ≠ 0 := by
    intro i _; apply Nat.pos_iff_ne_zero.mp; apply Nat.choose_pos; have := i.isLt; omega
  have hPne : (∏ i : Fin (2 * m), (4 * m - 1).choose (2 * i.val)) ≠ 0 :=
    prod_ne_zero_iff.mpr hCne
  have hBne : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hFne : (2 * m).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hXne : X ≠ 0 := by
    rw [hX]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hPne) hBne) (pow_ne_zero _ hFne)
  have hXval : padicValNat 2 X = V := by
    rw [hX, padicValNat.mul (mul_ne_zero (pow_ne_zero _ hPne) hBne) (pow_ne_zero _ hFne),
      padicValNat.mul (pow_ne_zero _ hPne) hBne, padicValNat.pow, padicValNat.pow,
      padicValNat_prod_eq _ _ hCne, padicValNat_centralBinom, hV, hvC]
    ring
  have hndvd : ¬ (2 : ℤ) ^ (V + 1) ∣ (X : ℤ) := by
    intro hd
    have hd' : 2 ^ (V + 1) ∣ X := by exact_mod_cast hd
    have := (padicValNat_dvd_iff_le hXne).mp hd'
    omega
  -- conclusion
  intro hzero
  rw [hper, hsum] at hzero
  have hsplit : ∑ h, ∑ g, T h g = T z z + ∑ x ∈ (univ ×ˢ univ).erase (z, z), T x.1 x.2 := by
    have := add_sum_erase (univ ×ˢ univ) (fun x : (Fin (2 * m) → Fin (4 * m)) ×
      (Fin (2 * m) → Fin (4 * m)) => T x.1 x.2) (mem_product.mpr ⟨mem_univ (z, z).1, mem_univ (z, z).2⟩)
    rw [← sum_product' (f := T)]
    exact this.symm
  rw [hsplit] at hzero
  have hpow : ((-1 : ℤ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsum0 : T z z + ∑ x ∈ (univ ×ˢ univ).erase (z, z), T x.1 x.2 = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hpow
  apply hndvd
  rw [← hlead, eq_neg_of_add_eq_zero_left hsum0]
  exact (dvd_neg).mpr (dvd_sum hrest)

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

theorem OMA.solution : OMA.R_oeis_a397445_R1_H1_R1_H1_R1.H1 :=
  KrawDev.permanent_ne_zero_two_pow_sub_four
