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
