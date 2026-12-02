import KrawDev.DistinctSum
import KrawDev.Defs

/-!
# Shapes: column sums over admissible placements with prescribed numbers of columns

* `injFun M X`, `distinct_sum_dvd_type`: DS over an arbitrary finite nonempty index type.
* `IV_prod_choose`: `∏_{x ∈ s} C(c, k x)` is `IV (∑ k)` for `s` nonempty, all `k x ≥ 1`.
* `repf ψ x`: the least row in the column of `x`; `IsRep`, `leaders`, `Good`: representative structure.
* `sideF`, `pair_sum_eq`: placements with prescribed representatives ↔ injective tuples on the leaders.
* `shape_sum_dvd_abstract`: for rows `α`, `β` (finite linear orders) with labels `≥ 1`, columns `< M`:
  `2 ^ tauC M K ∣ ∑ ψ ∈ A1 M j, ∑ φ ∈ A2 M j' ψ, PW la lb ψ φ` (`K ≥ ∑ la + ∑ lb`, `1 ≤ j + j'`).
* **`shape_sum_dvd`** (final):
  `(2:ℤ)^tauC (2*m) (∑ i, h i + ∑ i, g i) ∣
     ∑ ψ ∈ (Adm h).filter (fun ψ => (img ψ).card = j),
       ∑ φ ∈ (Adm g).filter (fun φ => (img φ).card = j' ∧ Disjoint (img ψ) (img φ)), wt h ψ * wt g φ`
  for `1 ≤ j + j'`.
Route: group `(ψ, φ)` by the representative functions of their kernels (`repf`), bijection with
injective maps on the blocks, then `distinct_sum_dvd_type`.
-/

namespace KrawDev

open Finset

/-- Injective maps `X → ℕ` with all values `< M`. -/
def injFun (M : ℕ) (X : Type*) [Fintype X] [DecidableEq X] : Finset (X → ℕ) :=
  (Fintype.piFinset fun _ : X => range M).filter Function.Injective

theorem mem_injFun {M : ℕ} {X : Type*} [Fintype X] [DecidableEq X] {c : X → ℕ} :
    c ∈ injFun M X ↔ (∀ x, c x < M) ∧ Function.Injective c := by
  simp [injFun, Fintype.mem_piFinset]

/-- DS over an arbitrary nonempty finite index type. -/
theorem distinct_sum_dvd_type (M K : ℕ) {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (f : X → ℕ → ℤ) (Ks : X → ℕ) (hIV : ∀ x, IV (Ks x) (f x)) (hK1 : ∀ x, 1 ≤ Ks x)
    (hKs : ∑ x, Ks x ≤ K) :
    (2 : ℤ) ^ tauC M K ∣ ∑ c ∈ injFun M X, ∏ x, f x (c x) := by
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  have ht : Fintype.card X ≠ 0 := Fintype.card_ne_zero
  have h := distinct_sum_dvd M K (Fintype.card X) (fun b => f (e.symm b)) (fun b => Ks (e.symm b))
    (fun b => hIV _) (fun b => hK1 _) ((le_of_eq (Fintype.sum_equiv e.symm _ _ (fun _ => rfl))).trans hKs) ht
  convert h using 1
  refine Finset.sum_nbij' (fun c => fun b => c (e.symm b)) (fun c' => fun x => c' (e x)) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [mem_injFun] at hc
    rw [mem_injTuples]
    exact ⟨fun b => hc.1 _, fun a b hab => e.symm.injective (hc.2 hab)⟩
  · intro c hc
    rw [mem_injTuples] at hc
    rw [mem_injFun]
    exact ⟨fun x => hc.1 _, fun a b hab => e.injective (hc.2 hab)⟩
  · intro c _; funext x; simp
  · intro c _; funext b; simp
  · intro c _
    exact Fintype.prod_equiv e _ _ (fun x => by simp)

/-- `C(c, k)` is an integer combination of `C(c, t)`, `1 ≤ t ≤ k`. -/
theorem IV_choose {k : ℕ} (hk : 1 ≤ k) : IV k (fun c => (c.choose k : ℤ)) := by
  refine ⟨fun t => if t = k then 1 else 0, fun c => ?_⟩
  simp [Finset.sum_ite_eq', Finset.mem_Icc, hk]

/-- A product of binomials `∏_{x ∈ s} C(c, k x)` over a nonempty set with all `k x ≥ 1` is `IV`. -/
theorem IV_prod_choose {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (k : ι → ℕ)
    (hk : ∀ x ∈ s, 1 ≤ k x) :
    IV (∑ x ∈ s, k x) (fun c => ∏ x ∈ s, (c.choose (k x) : ℤ)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using IV_choose (hk a (by simp))
  | cons a s ha hs ih =>
    rw [Finset.sum_cons]
    simp only [Finset.prod_cons]
    exact IV_mul (IV_choose (hk a (by simp))) (ih (fun x hx => hk x (by simp [hx])))

/-- DS over an arbitrary nonempty finite index type, with a common lower index `lo`. -/
theorem distinct_sum_dvd_type_lo (M K lo : ℕ) (hlo : 1 ≤ lo) {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X]
    (f : X → ℕ → ℤ) (Ks : X → ℕ) (hIV : ∀ x, IVL lo (Ks x) (f x)) (hK1 : ∀ x, lo ≤ Ks x)
    (hKs : ∑ x, Ks x ≤ K) :
    (2 : ℤ) ^ tauCL M lo K ∣ ∑ c ∈ injFun M X, ∏ x, f x (c x) := by
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  have ht : Fintype.card X ≠ 0 := Fintype.card_ne_zero
  have h := distinct_sum_dvd_lo M K lo hlo (Fintype.card X) (fun b => f (e.symm b))
    (fun b => Ks (e.symm b))
    (fun b => hIV _) (fun b => hK1 _) ((le_of_eq (Fintype.sum_equiv e.symm _ _ (fun _ => rfl))).trans hKs) ht
  convert h using 1
  refine Finset.sum_nbij' (fun c => fun b => c (e.symm b)) (fun c' => fun x => c' (e x)) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [mem_injFun] at hc
    rw [mem_injTuples]
    exact ⟨fun b => hc.1 _, fun a b hab => e.symm.injective (hc.2 hab)⟩
  · intro c hc
    rw [mem_injTuples] at hc
    rw [mem_injFun]
    exact ⟨fun x => hc.1 _, fun a b hab => e.injective (hc.2 hab)⟩
  · intro c _; funext x; simp
  · intro c _; funext b; simp
  · intro c _
    exact Fintype.prod_equiv e _ _ (fun x => by simp)

theorem IVL_choose {lo k : ℕ} (hlo : 1 ≤ lo) (hk : lo ≤ k) : IVL lo k (fun c => (c.choose k : ℤ)) := by
  refine ⟨fun t => if t = k then 1 else 0, fun c => ?_⟩
  simp [Finset.sum_ite_eq', Finset.mem_Icc, hk]

theorem IVL_prod_choose {ι : Type*} {lo : ℕ} (hlo : 1 ≤ lo) (s : Finset ι) (hs : s.Nonempty)
    (k : ι → ℕ) (hk : ∀ x ∈ s, lo ≤ k x) :
    IVL lo (∑ x ∈ s, k x) (fun c => ∏ x ∈ s, (c.choose (k x) : ℤ)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using IVL_choose hlo (hk a (by simp))
  | cons a s ha hs ih =>
    rw [Finset.sum_cons]
    simp only [Finset.prod_cons]
    have := IVL_mul hlo hlo (IVL_choose hlo (hk a (by simp))) (ih (fun x hx => hk x (by simp [hx])))
    rwa [max_self] at this

section Rep

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The smallest row with the same column as `x`. -/
def repf (ψ : α → ℕ) (x : α) : α :=
  (Finset.univ.filter (fun y => ψ y = ψ x)).min' ⟨x, by simp⟩

theorem repf_val (ψ : α → ℕ) (x : α) : ψ (repf ψ x) = ψ x := by
  have h := Finset.min'_mem (Finset.univ.filter (fun y => ψ y = ψ x)) ⟨x, by simp⟩
  exact (Finset.mem_filter.1 h).2

theorem repf_le (ψ : α → ℕ) (x : α) : repf ψ x ≤ x :=
  Finset.min'_le _ _ (by simp)

theorem repf_eq_iff (ψ : α → ℕ) (x y : α) : repf ψ x = repf ψ y ↔ ψ x = ψ y := by
  constructor
  · intro h
    rw [← repf_val ψ x, ← repf_val ψ y, h]
  · intro h
    apply le_antisymm
    · exact Finset.min'_le _ _ (by simp [repf_val, h])
    · exact Finset.min'_le _ _ (by simp [repf_val, h])

theorem repf_idem (ψ : α → ℕ) (x : α) : repf ψ (repf ψ x) = repf ψ x :=
  (repf_eq_iff ψ _ _).2 (repf_val ψ x)

/-- `ρ` is a representative function: `ρ x ≤ x` and `ρ` is idempotent. -/
def IsRep (ρ : α → α) : Prop := (∀ x, ρ x ≤ x) ∧ (∀ x, ρ (ρ x) = ρ x)

theorem isRep_repf (ψ : α → ℕ) : IsRep (repf ψ) := ⟨repf_le ψ, repf_idem ψ⟩

/-- The set of leaders (fixed points of `ρ`). -/
def leaders (ρ : α → α) : Finset α := Finset.univ.filter (fun b => ρ b = b)

theorem card_leaders_repf (ψ : α → ℕ) :
    (leaders (repf ψ)).card = (Finset.univ.image ψ).card := by
  have himg : Finset.univ.image ψ = (leaders (repf ψ)).image ψ := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, leaders, Finset.mem_filter]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨repf ψ y, repf_idem ψ y, repf_val ψ y⟩
    · rintro ⟨b, -, rfl⟩
      exact ⟨b, rfl⟩
  rw [himg]
  symm
  apply Finset.card_image_of_injOn
  intro b hb b' hb' h
  simp only [leaders, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hb hb'
  have := (repf_eq_iff ψ b b').2 h
  rwa [hb, hb'] at this

theorem card_fiber_repf_le {ψ : α → ℕ} (h : ∀ c, (Finset.univ.filter fun y => ψ y = c).card ≤ 2)
    (b : α) : (Finset.univ.filter fun y => repf ψ y = b).card ≤ 2 := by
  by_cases hb : ∃ y0, repf ψ y0 = b
  · obtain ⟨y0, rfl⟩ := hb
    have : (Finset.univ.filter fun y => repf ψ y = repf ψ y0) =
        Finset.univ.filter fun y => ψ y = ψ y0 := by
      ext y; simp [repf_eq_iff]
    rw [this]
    exact h _
  · push_neg at hb
    have : (Finset.univ.filter fun y => repf ψ y = b) = ∅ := by
      ext y; simp [hb y]
    rw [this]; simp

/-- Column of row `x` when leader `b` sits in column `u b`. -/
def sideF (ρ : α → α) (hρ : IsRep ρ) (u : {b : α // ρ b = b} → ℕ) (x : α) : ℕ :=
  u ⟨ρ x, hρ.2 x⟩

theorem sideF_eq_iff {ρ : α → α} (hρ : IsRep ρ) {u : {b : α // ρ b = b} → ℕ}
    (hu : Function.Injective u) (x y : α) : sideF ρ hρ u x = sideF ρ hρ u y ↔ ρ x = ρ y := by
  unfold sideF
  rw [hu.eq_iff]
  simp [Subtype.ext_iff]

theorem repf_sideF {ρ : α → α} (hρ : IsRep ρ) {u : {b : α // ρ b = b} → ℕ}
    (hu : Function.Injective u) : repf (sideF ρ hρ u) = ρ := by
  funext x
  apply le_antisymm
  · exact Finset.min'_le _ _ (by simp [sideF_eq_iff hρ hu, hρ.2 x])
  · have h1 := repf_val (sideF ρ hρ u) x
    have h2 := (sideF_eq_iff hρ hu _ _).1 h1
    rw [← h2]
    exact hρ.1 _

theorem fiber_sideF_le {ρ : α → α} (hρ : IsRep ρ) {u : {b : α // ρ b = b} → ℕ}
    (hu : Function.Injective u) (hf : ∀ b, (Finset.univ.filter fun y => ρ y = b).card ≤ 2)
    (c : ℕ) : (Finset.univ.filter fun y => sideF ρ hρ u y = c).card ≤ 2 := by
  by_cases hc : ∃ y0, sideF ρ hρ u y0 = c
  · obtain ⟨y0, rfl⟩ := hc
    have : (Finset.univ.filter fun y => sideF ρ hρ u y = sideF ρ hρ u y0) =
        Finset.univ.filter fun y => ρ y = ρ y0 := by
      ext y; simp [sideF_eq_iff hρ hu]
    rw [this]
    exact hf _
  · push_neg at hc
    have : (Finset.univ.filter fun y => sideF ρ hρ u y = c) = ∅ := by
      ext y; simp [hc y]
    rw [this]; simp

theorem image_sideF {ρ : α → α} (hρ : IsRep ρ) (u : {b : α // ρ b = b} → ℕ) :
    Finset.univ.image (sideF ρ hρ u) = Finset.univ.image u := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨b, rfl⟩
    refine ⟨b.1, ?_⟩
    unfold sideF
    congr 1
    exact Subtype.ext b.2

theorem card_image_sideF {ρ : α → α} (hρ : IsRep ρ) {u : {b : α // ρ b = b} → ℕ}
    (hu : Function.Injective u) :
    (Finset.univ.image (sideF ρ hρ u)).card = (leaders ρ).card := by
  rw [image_sideF, Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_subtype]
  rfl

/-- `ψ` is recovered from its leader columns. -/
theorem sideF_of_repf {ψ : α → ℕ} (hρ : IsRep (repf ψ)) :
    ψ = sideF (repf ψ) hρ (fun b => ψ b.1) := by
  funext x
  unfold sideF
  exact (repf_val ψ x).symm

end Rep

section Pair

variable {α β : Type*} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]

open Classical in
/-- Placements of the rows `α` in columns `< M`: at most two rows per column, exactly `j` columns. -/
noncomputable def A1 (M j : ℕ) : Finset (α → ℕ) :=
  (Fintype.piFinset fun _ : α => range M).filter fun ψ =>
    (∀ c, (Finset.univ.filter fun y => ψ y = c).card ≤ 2) ∧ (Finset.univ.image ψ).card = j

open Classical in
/-- Placements of the rows `β`, using columns disjoint from those of `ψ`. -/
noncomputable def A2 (M j' : ℕ) (ψ : α → ℕ) : Finset (β → ℕ) :=
  (Fintype.piFinset fun _ : β => range M).filter fun φ =>
    (∀ c, (Finset.univ.filter fun y => φ y = c).card ≤ 2) ∧ (Finset.univ.image φ).card = j' ∧
      Disjoint (Finset.univ.image ψ) (Finset.univ.image φ)

/-- Binomial weight of a pair of placements. -/
def PW (la : α → ℕ) (lb : β → ℕ) (ψ : α → ℕ) (φ : β → ℕ) : ℤ :=
  (∏ x, (((ψ x).choose (la x) : ℕ) : ℤ)) * ∏ y, (((φ y).choose (lb y) : ℕ) : ℤ)

/-- `ρ` is a representative function whose blocks have size `≤ 2` and which has `j` leaders. -/
def Good (ρ : α → α) (j : ℕ) : Prop :=
  IsRep ρ ∧ (∀ b, (Finset.univ.filter fun y => ρ y = b).card ≤ 2) ∧ (leaders ρ).card = j

theorem good_repf {M j : ℕ} {ψ : α → ℕ} (h : ψ ∈ (A1 M j : Finset (α → ℕ))) : Good (repf ψ) j := by
  simp only [A1, Finset.mem_filter] at h
  exact ⟨isRep_repf ψ, card_fiber_repf_le h.2.1, by rw [card_leaders_repf]; exact h.2.2⟩

/-- Weight of a block of rows sharing the column `v`. -/
def blockF {γ : Type*} [Fintype γ] [DecidableEq γ] (ρ : γ → γ) (la : γ → ℕ) (b : {b : γ // ρ b = b}) :
    ℕ → ℤ :=
  fun v => ∏ y ∈ Finset.univ.filter (fun y => ρ y = b.1), (((v.choose (la y)) : ℕ) : ℤ)

theorem prod_blocks {γ : Type*} [Fintype γ] [LinearOrder γ] {ρ : γ → γ} (hρ : IsRep ρ)
    (ψ : γ → ℕ) (hψ : ∀ x, ψ (ρ x) = ψ x) (la : γ → ℕ) :
    ∏ x, (((ψ x).choose (la x) : ℕ) : ℤ) = ∏ b : {b : γ // ρ b = b}, blockF ρ la b (ψ b.1) := by
  have h1 : ∏ x, (((ψ x).choose (la x) : ℕ) : ℤ) = ∏ x, (((ψ (ρ x)).choose (la x) : ℕ) : ℤ) :=
    Finset.prod_congr rfl fun x _ => by rw [hψ]
  rw [h1, ← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := leaders ρ) (g := ρ)
    (fun x _ => by simp [leaders, hρ.2 x])]
  rw [Finset.prod_subtype (leaders ρ) (p := fun b => ρ b = b) (fun b => by simp [leaders])
    (fun b => ∏ y ∈ Finset.univ.filter (fun y => ρ y = b), (((ψ (ρ y)).choose (la y) : ℕ) : ℤ))]
  refine Finset.prod_congr rfl fun b _ => ?_
  unfold blockF
  refine Finset.prod_congr rfl fun y hy => ?_
  rw [(Finset.mem_filter.1 hy).2]

open Classical in
theorem pair_sum_eq {M j j' : ℕ} (la : α → ℕ) (lb : β → ℕ) {ρ1 : α → α} {ρ2 : β → β}
    (h1 : Good ρ1 j) (h2 : Good ρ2 j') :
    ∑ ψ ∈ (A1 M j : Finset (α → ℕ)).filter (fun ψ => repf ψ = ρ1),
      ∑ φ ∈ ((A2 M j' ψ : Finset (β → ℕ)).filter (fun φ => repf φ = ρ2)), PW la lb ψ φ =
    ∑ c ∈ injFun M ({b : α // ρ1 b = b} ⊕ {b : β // ρ2 b = b}),
      ∏ x, Sum.elim (blockF ρ1 la) (blockF ρ2 lb) x (c x) := by
  obtain ⟨hr1, hf1, hc1⟩ := h1
  obtain ⟨hr2, hf2, hc2⟩ := h2
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p => (Sum.elim (fun b : {b : α // ρ1 b = b} => p.1 b.1)
      (fun b : {b : β // ρ2 b = b} => p.2 b.1) : _ ⊕ _ → ℕ))
    (fun c => (⟨sideF ρ1 hr1 (fun b => c (Sum.inl b)), sideF ρ2 hr2 (fun b => c (Sum.inr b))⟩ :
      Σ _ : α → ℕ, β → ℕ)) ?_ ?_ ?_ ?_ ?_
  · -- hi
    intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter, A1, A2, Fintype.mem_piFinset,
      Finset.mem_range] at hp
    obtain ⟨⟨⟨hv1, hfib1, hcard1⟩, hrep1⟩, ⟨⟨hv2, hfib2, hcard2, hdisj⟩, hrep2⟩⟩ := hp
    rw [mem_injFun]
    refine ⟨?_, ?_⟩
    · rintro (b | b)
      · exact hv1 _
      · exact hv2 _
    · rintro (b | b) (b' | b') hab
      · simp only [Sum.elim_inl] at hab
        have := (repf_eq_iff p.1 _ _).2 hab
        rw [hrep1, b.2, b'.2] at this
        exact congrArg Sum.inl (Subtype.ext this)
      · simp only [Sum.elim_inl, Sum.elim_inr] at hab
        exact absurd (Finset.disjoint_left.1 hdisj (Finset.mem_image_of_mem p.1 (Finset.mem_univ b.1))
          (hab ▸ Finset.mem_image_of_mem p.2 (Finset.mem_univ b'.1))) (by simp)
      · simp only [Sum.elim_inl, Sum.elim_inr] at hab
        exact absurd (Finset.disjoint_left.1 hdisj (Finset.mem_image_of_mem p.1 (Finset.mem_univ b'.1))
          (hab ▸ Finset.mem_image_of_mem p.2 (Finset.mem_univ b.1))) (by simp)
      · simp only [Sum.elim_inr] at hab
        have := (repf_eq_iff p.2 _ _).2 hab
        rw [hrep2, b.2, b'.2] at this
        exact congrArg Sum.inr (Subtype.ext this)
  · -- hj
    intro c hc
    rw [mem_injFun] at hc
    obtain ⟨hcv, hcinj⟩ := hc
    have hu1 : Function.Injective (fun b : {b : α // ρ1 b = b} => c (Sum.inl b)) :=
      hcinj.comp Sum.inl_injective
    have hu2 : Function.Injective (fun b : {b : β // ρ2 b = b} => c (Sum.inr b)) :=
      hcinj.comp Sum.inr_injective
    simp only [Finset.mem_sigma, Finset.mem_filter, A1, A2, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨⟨⟨fun x => hcv _, fiber_sideF_le hr1 hu1 hf1, ?_⟩, repf_sideF hr1 hu1⟩,
      ⟨⟨fun y => hcv _, fiber_sideF_le hr2 hu2 hf2, ?_, ?_⟩, repf_sideF hr2 hu2⟩⟩
    · rw [card_image_sideF hr1 hu1]; exact hc1
    · rw [card_image_sideF hr2 hu2]; exact hc2
    · rw [image_sideF, image_sideF, Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv1 hv2
      obtain ⟨b, rfl⟩ := hv1
      obtain ⟨b', hb'⟩ := hv2
      exact absurd (hcinj hb') (by simp)
  · -- left_inv
    intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter, A1, A2, Fintype.mem_piFinset,
      Finset.mem_range] at hp
    obtain ⟨⟨⟨hv1, hfib1, hcard1⟩, hrep1⟩, ⟨⟨hv2, hfib2, hcard2, hdisj⟩, hrep2⟩⟩ := hp
    have e1 : ∀ x, p.1 (ρ1 x) = p.1 x := fun x => by
      have := repf_val p.1 x; rwa [hrep1] at this
    have e2 : ∀ y, p.2 (ρ2 y) = p.2 y := fun y => by
      have := repf_val p.2 y; rwa [hrep2] at this
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · funext x; exact e1 x
    · funext y; exact e2 y
  · -- right_inv
    intro c _
    funext x
    rcases x with b | b
    · show c (Sum.inl ⟨ρ1 b.1, hr1.2 b.1⟩) = c (Sum.inl b)
      congr 2; exact Subtype.ext b.2
    · show c (Sum.inr ⟨ρ2 b.1, hr2.2 b.1⟩) = c (Sum.inr b)
      congr 2; exact Subtype.ext b.2
  · -- value
    intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter, A1, A2, Fintype.mem_piFinset,
      Finset.mem_range] at hp
    obtain ⟨⟨⟨hv1, hfib1, hcard1⟩, hrep1⟩, ⟨⟨hv2, hfib2, hcard2, hdisj⟩, hrep2⟩⟩ := hp
    have e1 : ∀ x, p.1 (ρ1 x) = p.1 x := fun x => by
      have := repf_val p.1 x; rwa [hrep1] at this
    have e2 : ∀ y, p.2 (ρ2 y) = p.2 y := fun y => by
      have := repf_val p.2 y; rwa [hrep2] at this
    show PW la lb p.1 p.2 = ∏ x, Sum.elim (blockF ρ1 la) (blockF ρ2 lb) x _
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    unfold PW
    rw [prod_blocks hr1 p.1 e1 la, prod_blocks hr2 p.2 e2 lb]

theorem good_repf2 {M j' : ℕ} {ψ : α → ℕ} {φ : β → ℕ} (h : φ ∈ (A2 M j' ψ : Finset (β → ℕ))) :
    Good (repf φ) j' := by
  simp only [A2, Finset.mem_filter] at h
  exact ⟨isRep_repf φ, card_fiber_repf_le h.2.1, by rw [card_leaders_repf]; exact h.2.2.1⟩

/-- Block sizes: the sum of the labels in a block. -/
def blockK {γ : Type*} [Fintype γ] [DecidableEq γ] (ρ : γ → γ) (la : γ → ℕ)
    (b : {b : γ // ρ b = b}) : ℕ :=
  ∑ y ∈ Finset.univ.filter (fun y => ρ y = b.1), la y

theorem sum_blocks {γ : Type*} [Fintype γ] [LinearOrder γ] {ρ : γ → γ} (hρ : IsRep ρ)
    (la : γ → ℕ) : ∑ b : {b : γ // ρ b = b}, blockK ρ la b = ∑ y, la y := by
  simp only [blockK]
  rw [← Finset.sum_subtype (leaders ρ) (p := fun b => ρ b = b) (fun b => by simp [leaders])
    (fun b => ∑ y ∈ Finset.univ.filter (fun y => ρ y = b), la y)]
  exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := leaders ρ) (g := ρ)
    (fun x _ => by simp [leaders, hρ.2 x]) la

open Classical in
theorem shape_sum_dvd_abstract (M K j j' : ℕ) (la : α → ℕ) (lb : β → ℕ) (hla : ∀ x, 1 ≤ la x)
    (hlb : ∀ y, 1 ≤ lb y) (hjj : 1 ≤ j + j') (hK : ∑ x, la x + ∑ y, lb y ≤ K) :
    (2 : ℤ) ^ tauC M K ∣ ∑ ψ ∈ (A1 M j : Finset (α → ℕ)),
      ∑ φ ∈ (A2 M j' ψ : Finset (β → ℕ)), PW la lb ψ φ := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := (A1 M j : Finset (α → ℕ))) (t := Finset.univ)
    (g := fun ψ => repf ψ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.dvd_sum
  intro ρ1 _
  have hswap : ∑ ψ ∈ (A1 M j : Finset (α → ℕ)).filter (fun ψ => repf ψ = ρ1),
      ∑ φ ∈ (A2 M j' ψ : Finset (β → ℕ)), PW la lb ψ φ =
      ∑ ρ2 : β → β, ∑ ψ ∈ (A1 M j : Finset (α → ℕ)).filter (fun ψ => repf ψ = ρ1),
        ∑ φ ∈ ((A2 M j' ψ : Finset (β → ℕ)).filter (fun φ => repf φ = ρ2)), PW la lb ψ φ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    exact (Finset.sum_fiberwise_of_maps_to (s := (A2 M j' ψ : Finset (β → ℕ))) (t := Finset.univ)
      (g := fun φ => repf φ) (fun _ _ => Finset.mem_univ _) _).symm
  rw [hswap]
  apply Finset.dvd_sum
  intro ρ2 _
  by_cases hgood : Good ρ1 j ∧ Good ρ2 j'
  · obtain ⟨h1, h2⟩ := hgood
    rw [pair_sum_eq la lb h1 h2]
    have : Nonempty ({b : α // ρ1 b = b} ⊕ {b : β // ρ2 b = b}) := by
      by_cases hj : j = 0
      · have hpos : 0 < (leaders ρ2).card := by rw [h2.2.2]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.1 hpos
        exact ⟨Sum.inr ⟨b, by simpa [leaders] using hb⟩⟩
      · have hpos : 0 < (leaders ρ1).card := by rw [h1.2.2]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.1 hpos
        exact ⟨Sum.inl ⟨b, by simpa [leaders] using hb⟩⟩
    refine distinct_sum_dvd_type M K (Sum.elim (blockF ρ1 la) (blockF ρ2 lb))
      (Sum.elim (blockK ρ1 la) (blockK ρ2 lb)) ?_ ?_ ?_
    · rintro (b | b)
      · exact IV_prod_choose _ ⟨b.1, by simp [b.2]⟩ la (fun y _ => hla y)
      · exact IV_prod_choose _ ⟨b.1, by simp [b.2]⟩ lb (fun y _ => hlb y)
    · rintro (b | b)
      · show 1 ≤ ∑ y ∈ Finset.univ.filter (fun y => ρ1 y = b.1), la y
        exact le_trans (hla b.1) (Finset.single_le_sum (f := la) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩))
      · show 1 ≤ ∑ y ∈ Finset.univ.filter (fun y => ρ2 y = b.1), lb y
        exact le_trans (hlb b.1) (Finset.single_le_sum (f := lb) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩))
    · rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [sum_blocks h1.1 la, sum_blocks h2.1 lb]
      exact hK
  · rw [Finset.sum_eq_zero (fun ψ hψ => Finset.sum_eq_zero (fun φ hφ => ?_))]
    · exact dvd_zero _
    · exfalso
      apply hgood
      rw [Finset.mem_filter] at hψ hφ
      refine ⟨?_, ?_⟩
      · have := good_repf hψ.1
        rwa [hψ.2] at this
      · have := good_repf2 hφ.1
        rwa [hφ.2] at this

open Classical in
theorem shape_sum_dvd_abstract_lo (M K lo j j' : ℕ) (hlo : 1 ≤ lo) (la : α → ℕ) (lb : β → ℕ) (hla : ∀ x, lo ≤ la x)
    (hlb : ∀ y, lo ≤ lb y) (hjj : 1 ≤ j + j') (hK : ∑ x, la x + ∑ y, lb y ≤ K) :
    (2 : ℤ) ^ tauCL M lo K ∣ ∑ ψ ∈ (A1 M j : Finset (α → ℕ)),
      ∑ φ ∈ (A2 M j' ψ : Finset (β → ℕ)), PW la lb ψ φ := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := (A1 M j : Finset (α → ℕ))) (t := Finset.univ)
    (g := fun ψ => repf ψ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.dvd_sum
  intro ρ1 _
  have hswap : ∑ ψ ∈ (A1 M j : Finset (α → ℕ)).filter (fun ψ => repf ψ = ρ1),
      ∑ φ ∈ (A2 M j' ψ : Finset (β → ℕ)), PW la lb ψ φ =
      ∑ ρ2 : β → β, ∑ ψ ∈ (A1 M j : Finset (α → ℕ)).filter (fun ψ => repf ψ = ρ1),
        ∑ φ ∈ ((A2 M j' ψ : Finset (β → ℕ)).filter (fun φ => repf φ = ρ2)), PW la lb ψ φ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    exact (Finset.sum_fiberwise_of_maps_to (s := (A2 M j' ψ : Finset (β → ℕ))) (t := Finset.univ)
      (g := fun φ => repf φ) (fun _ _ => Finset.mem_univ _) _).symm
  rw [hswap]
  apply Finset.dvd_sum
  intro ρ2 _
  by_cases hgood : Good ρ1 j ∧ Good ρ2 j'
  · obtain ⟨h1, h2⟩ := hgood
    rw [pair_sum_eq la lb h1 h2]
    have : Nonempty ({b : α // ρ1 b = b} ⊕ {b : β // ρ2 b = b}) := by
      by_cases hj : j = 0
      · have hpos : 0 < (leaders ρ2).card := by rw [h2.2.2]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.1 hpos
        exact ⟨Sum.inr ⟨b, by simpa [leaders] using hb⟩⟩
      · have hpos : 0 < (leaders ρ1).card := by rw [h1.2.2]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.1 hpos
        exact ⟨Sum.inl ⟨b, by simpa [leaders] using hb⟩⟩
    refine distinct_sum_dvd_type_lo M K lo hlo (Sum.elim (blockF ρ1 la) (blockF ρ2 lb))
      (Sum.elim (blockK ρ1 la) (blockK ρ2 lb)) ?_ ?_ ?_
    · rintro (b | b)
      · exact IVL_prod_choose hlo _ ⟨b.1, by simp [b.2]⟩ la (fun y _ => hla y)
      · exact IVL_prod_choose hlo _ ⟨b.1, by simp [b.2]⟩ lb (fun y _ => hlb y)
    · rintro (b | b)
      · show lo ≤ ∑ y ∈ Finset.univ.filter (fun y => ρ1 y = b.1), la y
        exact le_trans (hla b.1) (Finset.single_le_sum (f := la) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩))
      · show lo ≤ ∑ y ∈ Finset.univ.filter (fun y => ρ2 y = b.1), lb y
        exact le_trans (hlb b.1) (Finset.single_le_sum (f := lb) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩))
    · rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [sum_blocks h1.1 la, sum_blocks h2.1 lb]
      exact hK
  · rw [Finset.sum_eq_zero (fun ψ hψ => Finset.sum_eq_zero (fun φ hφ => ?_))]
    · exact dvd_zero _
    · exfalso
      apply hgood
      rw [Finset.mem_filter] at hψ hφ
      refine ⟨?_, ?_⟩
      · have := good_repf hψ.1
        rwa [hψ.2] at this
      · have := good_repf2 hφ.1
        rwa [hφ.2] at this

end Pair

section Concrete

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

theorem fib_val_iff {M : ℕ} (ψ : γ → Fin M) :
    (∀ c : Fin M, (Finset.univ.filter fun y => ψ y = c).card ≤ 2) ↔
      (∀ c : ℕ, (Finset.univ.filter fun y => (ψ y : ℕ) = c).card ≤ 2) := by
  constructor
  · intro h c
    by_cases hc : c < M
    · have : (Finset.univ.filter fun y => (ψ y : ℕ) = c) =
          Finset.univ.filter fun y => ψ y = ⟨c, hc⟩ := by
        ext y; simp [Fin.ext_iff]
      rw [this]; exact h _
    · have : (Finset.univ.filter fun y => (ψ y : ℕ) = c) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy; exact hc (hy ▸ (ψ y).isLt)
      rw [this]; simp
  · intro h c
    have : (Finset.univ.filter fun y => ψ y = c) = Finset.univ.filter fun y => (ψ y : ℕ) = c := by
      ext y; simp [Fin.ext_iff]
    rw [this]; exact h _

theorem card_image_val {M : ℕ} (ψ : γ → Fin M) :
    (Finset.univ.image (fun x => (ψ x : ℕ))).card = (Finset.univ.image ψ).card := by
  have : Finset.univ.image (fun x => (ψ x : ℕ)) = (Finset.univ.image ψ).image (fun c : Fin M => (c : ℕ)) := by
    rw [Finset.image_image]; rfl
  rw [this]
  exact Finset.card_image_of_injective _ Fin.val_injective

theorem disjoint_image_val {γ' : Type*} [Fintype γ'] [DecidableEq γ'] {M : ℕ} (ψ : γ → Fin M)
    (φ : γ' → Fin M) :
    Disjoint (Finset.univ.image (fun x => (ψ x : ℕ))) (Finset.univ.image (fun x => (φ x : ℕ))) ↔
      Disjoint (Finset.univ.image ψ) (Finset.univ.image φ) := by
  constructor
  · intro hd
    rw [Finset.disjoint_left]
    intro c hc hc'
    rw [Finset.mem_image] at hc hc'
    obtain ⟨x, -, rfl⟩ := hc
    obtain ⟨y, -, hy⟩ := hc'
    exact Finset.disjoint_left.1 hd
      (Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.2 ⟨y, Finset.mem_univ _, by rw [hy]⟩)
  · intro hd
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [Finset.mem_image] at hv hv'
    obtain ⟨x, -, rfl⟩ := hv
    obtain ⟨y, -, hy⟩ := hv'
    exact Finset.disjoint_left.1 hd
      (Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.2 ⟨y, Finset.mem_univ _, Fin.ext hy⟩)

end Concrete

open Classical in
theorem shape_sum_dvd (m : ℕ) (h g : Fin (2 * m) → ℕ) (j j' : ℕ) (hjj : 1 ≤ j + j') :
    (2 : ℤ) ^ tauC (2 * m) (∑ i, h i + ∑ i, g i) ∣
      ∑ ψ ∈ (Adm h).filter (fun ψ => (img ψ).card = j),
        ∑ φ ∈ (Adm g).filter (fun φ => (img φ).card = j' ∧ Disjoint (img ψ) (img φ)),
          wt h ψ * wt g φ := by
  have hla : ∀ x : {i // i ∈ supp h}, 1 ≤ h x.1 := fun x => by
    have := x.2; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
    omega
  have hlb : ∀ y : {i // i ∈ supp g}, 1 ≤ g y.1 := fun y => by
    have := y.2; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
    omega
  have hK : ∑ x : {i // i ∈ supp h}, h x.1 + ∑ y : {i // i ∈ supp g}, g y.1 ≤
      ∑ i, h i + ∑ i, g i := by
    rw [Finset.sum_coe_sort (supp h) h, Finset.sum_coe_sort (supp g) g]
    simp only [supp, Finset.sum_filter_ne_zero]
    exact le_refl _
  refine (shape_sum_dvd_abstract (2 * m) _ j j' (fun x : {i // i ∈ supp h} => h x.1)
    (fun y : {i // i ∈ supp g} => g y.1) hla hlb hjj hK).trans (dvd_of_eq ?_)
  rw [Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ => (⟨fun x => (p.1 x : ℕ), fun y => (p.2 y : ℕ)⟩ :
    Σ _ : {i // i ∈ supp h} → ℕ, {i // i ∈ supp g} → ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [Finset.mem_filter] at hp1 hp2
    have hAdm1 : ∀ c, (Finset.univ.filter fun y => p.1 y = c).card ≤ 2 := by
      have := hp1.1; simpa only [Adm, Finset.mem_filter, Finset.mem_univ, true_and] using this
    have hAdm2 : ∀ c, (Finset.univ.filter fun y => p.2 y = c).card ≤ 2 := by
      have := hp2.1; simpa only [Adm, Finset.mem_filter, Finset.mem_univ, true_and] using this
    have hc1 : (Finset.univ.image p.1).card = j := hp1.2
    have hc2 : (Finset.univ.image p.2).card = j' := hp2.2.1
    have hd : Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2) := hp2.2.2
    simp only [Finset.mem_sigma, A1, A2, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨⟨fun x => (p.1 x).isLt, (fib_val_iff _).1 hAdm1, by rw [card_image_val]; exact hc1⟩,
      fun y => (p.2 y).isLt, (fib_val_iff _).1 hAdm2, by rw [card_image_val]; exact hc2,
      (disjoint_image_val _ _).2 hd⟩
  · intro p hp p' hp' hpp
    have h1 : p.1 = p'.1 := by
      funext x; exact Fin.ext (congrFun (Sigma.mk.inj_iff.1 hpp).1 x)
    have h2 : p.2 = p'.2 := by
      have := (Sigma.mk.inj_iff.1 hpp).2
      funext y; exact Fin.ext (congrFun (eq_of_heq this) y)
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro q hq
    simp only [Finset.mem_sigma, A1, A2, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range] at hq
    obtain ⟨⟨hv1, hf1, hc1⟩, hv2, hf2, hc2, hd⟩ := hq
    let ψ : {i // i ∈ supp h} → Fin (2 * m) := fun x => ⟨q.1 x, hv1 x⟩
    let φ : {i // i ∈ supp g} → Fin (2 * m) := fun y => ⟨q.2 y, hv2 y⟩
    have eψ : (fun x => (ψ x : ℕ)) = q.1 := rfl
    have eφ : (fun y => (φ y : ℕ)) = q.2 := rfl
    refine ⟨⟨ψ, φ⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      refine ⟨Finset.mem_filter.2 ⟨?_, ?_⟩, Finset.mem_filter.2 ⟨?_, ?_, ?_⟩⟩
      · simp only [Adm, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (fib_val_iff ψ).2 hf1
      · show (Finset.univ.image ψ).card = j
        rw [← card_image_val, eψ]; exact hc1
      · simp only [Adm, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (fib_val_iff φ).2 hf2
      · show (Finset.univ.image φ).card = j'
        rw [← card_image_val, eφ]; exact hc2
      · show Disjoint (Finset.univ.image ψ) (Finset.univ.image φ)
        rw [← disjoint_image_val, eψ, eφ]; exact hd
    · exact Sigma.ext (by simpa using eψ) (heq_of_eq (by simpa using eφ))
  · intro p hp
    rfl

open Classical in
theorem shape_sum_dvd_lo (m : ℕ) (h g : Fin (2 * m) → ℕ) (lo : ℕ) (hlo1 : 1 ≤ lo)
    (hlo : ∀ i, h i ≠ 0 → lo ≤ h i) (hlog : ∀ i, g i ≠ 0 → lo ≤ g i) (j j' : ℕ) (hjj : 1 ≤ j + j') :
    (2 : ℤ) ^ tauCL (2 * m) lo (∑ i, h i + ∑ i, g i) ∣
      ∑ ψ ∈ (Adm h).filter (fun ψ => (img ψ).card = j),
        ∑ φ ∈ (Adm g).filter (fun φ => (img φ).card = j' ∧ Disjoint (img ψ) (img φ)),
          wt h ψ * wt g φ := by
  have hla : ∀ x : {i // i ∈ supp h}, lo ≤ h x.1 := fun x => by
    have := x.2; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hlo _ (by omega)
  have hlb : ∀ y : {i // i ∈ supp g}, lo ≤ g y.1 := fun y => by
    have := y.2; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hlog _ (by omega)
  have hK : ∑ x : {i // i ∈ supp h}, h x.1 + ∑ y : {i // i ∈ supp g}, g y.1 ≤
      ∑ i, h i + ∑ i, g i := by
    rw [Finset.sum_coe_sort (supp h) h, Finset.sum_coe_sort (supp g) g]
    simp only [supp, Finset.sum_filter_ne_zero]
    exact le_refl _
  refine (shape_sum_dvd_abstract_lo (2 * m) _ lo j j' hlo1 (fun x : {i // i ∈ supp h} => h x.1)
    (fun y : {i // i ∈ supp g} => g y.1) hla hlb hjj hK).trans (dvd_of_eq ?_)
  rw [Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ => (⟨fun x => (p.1 x : ℕ), fun y => (p.2 y : ℕ)⟩ :
    Σ _ : {i // i ∈ supp h} → ℕ, {i // i ∈ supp g} → ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [Finset.mem_filter] at hp1 hp2
    have hAdm1 : ∀ c, (Finset.univ.filter fun y => p.1 y = c).card ≤ 2 := by
      have := hp1.1; simpa only [Adm, Finset.mem_filter, Finset.mem_univ, true_and] using this
    have hAdm2 : ∀ c, (Finset.univ.filter fun y => p.2 y = c).card ≤ 2 := by
      have := hp2.1; simpa only [Adm, Finset.mem_filter, Finset.mem_univ, true_and] using this
    have hc1 : (Finset.univ.image p.1).card = j := hp1.2
    have hc2 : (Finset.univ.image p.2).card = j' := hp2.2.1
    have hd : Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2) := hp2.2.2
    simp only [Finset.mem_sigma, A1, A2, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨⟨fun x => (p.1 x).isLt, (fib_val_iff _).1 hAdm1, by rw [card_image_val]; exact hc1⟩,
      fun y => (p.2 y).isLt, (fib_val_iff _).1 hAdm2, by rw [card_image_val]; exact hc2,
      (disjoint_image_val _ _).2 hd⟩
  · intro p hp p' hp' hpp
    have h1 : p.1 = p'.1 := by
      funext x; exact Fin.ext (congrFun (Sigma.mk.inj_iff.1 hpp).1 x)
    have h2 : p.2 = p'.2 := by
      have := (Sigma.mk.inj_iff.1 hpp).2
      funext y; exact Fin.ext (congrFun (eq_of_heq this) y)
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro q hq
    simp only [Finset.mem_sigma, A1, A2, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range] at hq
    obtain ⟨⟨hv1, hf1, hc1⟩, hv2, hf2, hc2, hd⟩ := hq
    let ψ : {i // i ∈ supp h} → Fin (2 * m) := fun x => ⟨q.1 x, hv1 x⟩
    let φ : {i // i ∈ supp g} → Fin (2 * m) := fun y => ⟨q.2 y, hv2 y⟩
    have eψ : (fun x => (ψ x : ℕ)) = q.1 := rfl
    have eφ : (fun y => (φ y : ℕ)) = q.2 := rfl
    refine ⟨⟨ψ, φ⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      refine ⟨Finset.mem_filter.2 ⟨?_, ?_⟩, Finset.mem_filter.2 ⟨?_, ?_, ?_⟩⟩
      · simp only [Adm, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (fib_val_iff ψ).2 hf1
      · show (Finset.univ.image ψ).card = j
        rw [← card_image_val, eψ]; exact hc1
      · simp only [Adm, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (fib_val_iff φ).2 hf2
      · show (Finset.univ.image φ).card = j'
        rw [← card_image_val, eφ]; exact hc2
      · show Disjoint (Finset.univ.image ψ) (Finset.univ.image φ)
        rw [← disjoint_image_val, eψ, eφ]; exact hd
    · exact Sigma.ext (by simpa using eψ) (heq_of_eq (by simpa using eφ))
  · intro p hp
    rfl

end KrawDev
