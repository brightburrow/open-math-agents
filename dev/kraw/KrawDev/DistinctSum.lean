import Mathlib

/-!
# DS. Distinct column sums (2-adic divisibility)

* `IV K f`: `f : ℕ → ℤ` is an integer combination `∑_{1 ≤ t ≤ K} α_t C(c, t)`.
* `tauC M K = min_{1 ≤ t ≤ K} v₂ C(M, t+1)` (`0` if `K = 0`).
* `IV_mul`: `IV K f → IV L g → IV (K + L) (f · g)`.
* `sum_choose_range`: `∑_{c < M} C(c, t) = C(M, t+1)`.
* `IV_sum_dvd`: `IV K f → 2 ^ tauC M K ∣ ∑_{c < M} f c`.
* `distinct_sum_dvd` (**DS**): for `t ≠ 0`, `f : Fin t → ℕ → ℤ`, `Ks : Fin t → ℕ` with `IV (Ks b) (f b)`,
  `1 ≤ Ks b`, `∑ Ks ≤ K`:
  `(2 : ℤ) ^ tauC M K ∣ ∑ c ∈ injTuples M t, ∏ b, f b (c b)`,
  where `injTuples M t` (= `(piFinset fun _ => range M).filter Function.Injective`) is the set of
  injective `c : Fin t → ℕ` with all values `< M`; `mem_injTuples` characterises membership.
* `mergeF`, `sum_peel`, `sum_injTuples_succ`: the induction machinery (peel the last coordinate,
  `∑_{x ∉ image c'} = ∑_{x < M} − ∑_b f_last (c' b)`, merge `f_last` into `f_b₀`).
-/

namespace KrawDev

open Finset

/-- `f` is an integer combination of `C(c, t)`, `1 ≤ t ≤ K`. -/
def IV (K : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ α : ℕ → ℤ, ∀ c, f c = ∑ t ∈ Finset.Icc 1 K, α t * (c.choose t : ℤ)

/-- `min_{1 ≤ t ≤ K} v₂ C(M, t+1)`, and `0` if `K = 0`. -/
noncomputable def tauC (M K : ℕ) : ℕ :=
  if h : 1 ≤ K then
    (Finset.Icc 1 K).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, h⟩⟩ (fun t => padicValNat 2 (M.choose (t + 1)))
  else 0

theorem tauC_le {M K t : ℕ} (h1 : 1 ≤ t) (hK : t ≤ K) :
    tauC M K ≤ padicValNat 2 (M.choose (t + 1)) := by
  unfold tauC
  rw [dif_pos (le_trans h1 hK)]
  exact Finset.inf'_le _ (Finset.mem_Icc.2 ⟨h1, hK⟩)

theorem tauC_mono {M K K' : ℕ} (h1 : 1 ≤ K) (hK : K ≤ K') : tauC M K' ≤ tauC M K := by
  have e : tauC M K = (Finset.Icc 1 K).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, h1⟩⟩
      (fun t => padicValNat 2 (M.choose (t + 1))) := by
    unfold tauC; rw [dif_pos h1]
  rw [e]
  exact Finset.le_inf' _ _ fun t ht =>
    tauC_le (Finset.mem_Icc.1 ht).1 (le_trans (Finset.mem_Icc.1 ht).2 hK)

/-- Product expansion of binomials. -/
theorem choose_mul_choose_expand (c k l : ℕ) :
    c.choose k * c.choose l =
      ∑ ij ∈ antidiagonal l, c.choose (k + ij.1) * ((k + ij.1).choose k * k.choose ij.2) := by
  by_cases hk : k ≤ c
  · have hV := Nat.add_choose_eq (c - k) k l
    rw [Nat.sub_add_cancel hk] at hV
    rw [hV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    have h := Nat.choose_mul (n := c) (k := k + ij.1) (s := k) (by omega)
    rw [Nat.add_sub_cancel_left] at h
    rw [← mul_assoc, ← mul_assoc, h]
  · have h0 : c.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro ij _
    rw [Nat.choose_eq_zero_of_lt (show c < k + ij.1 by omega), zero_mul]

theorem swap4 (S A B : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ × ℕ → ℤ) :
    ∑ s ∈ S, ∑ k ∈ A, ∑ l ∈ B, ∑ ij ∈ antidiagonal l, F s k l ij =
      ∑ k ∈ A, ∑ l ∈ B, ∑ ij ∈ antidiagonal l, ∑ s ∈ S, F s k l ij :=
  calc ∑ s ∈ S, ∑ k ∈ A, ∑ l ∈ B, ∑ ij ∈ antidiagonal l, F s k l ij
      = ∑ k ∈ A, ∑ s ∈ S, ∑ l ∈ B, ∑ ij ∈ antidiagonal l, F s k l ij := Finset.sum_comm
    _ = ∑ k ∈ A, ∑ l ∈ B, ∑ s ∈ S, ∑ ij ∈ antidiagonal l, F s k l ij :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k ∈ A, ∑ l ∈ B, ∑ ij ∈ antidiagonal l, ∑ s ∈ S, F s k l ij :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm

theorem IV_mul {K L : ℕ} {f g : ℕ → ℤ} (hf : IV K f) (hg : IV L g) :
    IV (K + L) (fun c => f c * g c) := by
  obtain ⟨α, hα⟩ := hf
  obtain ⟨β, hβ⟩ := hg
  refine ⟨fun s => ∑ k ∈ Icc 1 K, ∑ l ∈ Icc 1 L, ∑ ij ∈ antidiagonal l,
    if k + ij.1 = s then
      α k * β l * (((k + ij.1).choose k * k.choose ij.2 : ℕ) : ℤ) else 0, fun c => ?_⟩
  have hswap : ∀ k ∈ Icc 1 K, ∀ l ∈ Icc 1 L, ∀ ij ∈ antidiagonal l,
      ∑ s ∈ Icc 1 (K + L), (if k + ij.1 = s then
        α k * β l * (((k + ij.1).choose k * k.choose ij.2 : ℕ) : ℤ) else 0) * (c.choose s : ℤ) =
      α k * β l * (((k + ij.1).choose k * k.choose ij.2 : ℕ) : ℤ) * (c.choose (k + ij.1) : ℤ) := by
    intro k hk l hl ij hij
    have hk' := Finset.mem_Icc.1 hk
    have hl' := Finset.mem_Icc.1 hl
    have hij' := HasAntidiagonal.mem_antidiagonal.1 hij
    have hmem : k + ij.1 ∈ Icc 1 (K + L) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq (Icc 1 (K + L)) (k + ij.1)
      (fun s => α k * β l * (((k + ij.1).choose k * k.choose ij.2 : ℕ) : ℤ) * (c.choose s : ℤ))]
    rw [if_pos hmem]
  calc f c * g c
      = (∑ k ∈ Icc 1 K, α k * (c.choose k : ℤ)) * (∑ l ∈ Icc 1 L, β l * (c.choose l : ℤ)) := by
        rw [hα c, hβ c]
    _ = ∑ k ∈ Icc 1 K, ∑ l ∈ Icc 1 L, α k * β l * ((c.choose k : ℤ) * (c.choose l : ℤ)) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = ∑ k ∈ Icc 1 K, ∑ l ∈ Icc 1 L, ∑ ij ∈ antidiagonal l,
          α k * β l * (((k + ij.1).choose k * k.choose ij.2 : ℕ) : ℤ) *
            (c.choose (k + ij.1) : ℤ) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        have h := choose_mul_choose_expand c k l
        have h' : (c.choose k : ℤ) * (c.choose l : ℤ) = ((∑ ij ∈ antidiagonal l,
            c.choose (k + ij.1) * ((k + ij.1).choose k * k.choose ij.2) : ℕ) : ℤ) := by
          rw [← h]; push_cast; ring
        rw [h', Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ij _ => ?_
        push_cast
        ring
    _ = ∑ k ∈ Icc 1 K, ∑ l ∈ Icc 1 L, ∑ ij ∈ antidiagonal l, ∑ s ∈ Icc 1 (K + L),
          (if k + ij.1 = s then
            α k * β l * (((k + ij.1).choose k * k.choose ij.2 : ℕ) : ℤ) else 0) * (c.choose s : ℤ) := by
        refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl =>
          Finset.sum_congr rfl fun ij hij => ?_
        exact (hswap k hk l hl ij hij).symm
    _ = ∑ s ∈ Icc 1 (K + L), (∑ k ∈ Icc 1 K, ∑ l ∈ Icc 1 L, ∑ ij ∈ antidiagonal l,
          if k + ij.1 = s then
            α k * β l * (((k + ij.1).choose k * k.choose ij.2 : ℕ) : ℤ) else 0) *
          (c.choose s : ℤ) := by
        simp_rw [Finset.sum_mul]
        exact (swap4 _ _ _ _).symm

theorem sum_choose_range (M t : ℕ) :
    ∑ c ∈ range M, (c.choose t : ℤ) = (M.choose (t + 1) : ℤ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' M t]
    push_cast
    ring

theorem IV_sum_dvd {M K : ℕ} {f : ℕ → ℤ} (h : IV K f) :
    (2 : ℤ) ^ tauC M K ∣ ∑ c ∈ range M, f c := by
  obtain ⟨α, hα⟩ := h
  have hs : ∑ c ∈ range M, f c = ∑ t ∈ Icc 1 K, α t * (M.choose (t + 1) : ℤ) := by
    simp_rw [hα]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, sum_choose_range]
  rw [hs]
  apply Finset.dvd_sum
  intro t ht
  rw [Finset.mem_Icc] at ht
  apply Dvd.dvd.mul_left
  have h1 : (2 : ℤ) ^ tauC M K ∣ (2 : ℤ) ^ padicValNat 2 (M.choose (t + 1)) :=
    pow_dvd_pow 2 (tauC_le ht.1 ht.2)
  have h2 : (2 : ℤ) ^ padicValNat 2 (M.choose (t + 1)) ∣ (M.choose (t + 1) : ℤ) := by
    exact_mod_cast (pow_padicValNat_dvd : 2 ^ padicValNat 2 (M.choose (t + 1)) ∣ M.choose (t + 1))
  exact h1.trans h2

/-- Injective tuples `Fin t → ℕ` with all values `< M`. -/
def injTuples (M t : ℕ) : Finset (Fin t → ℕ) :=
  (Fintype.piFinset fun _ : Fin t => range M).filter Function.Injective

theorem mem_injTuples {M t : ℕ} {c : Fin t → ℕ} :
    c ∈ injTuples M t ↔ (∀ b, c b < M) ∧ Function.Injective c := by
  simp [injTuples, Fintype.mem_piFinset]

/-- Peel the last coordinate of an injective tuple. -/
theorem sum_injTuples_succ (M t : ℕ) (G : (Fin (t + 1) → ℕ) → ℤ) :
    ∑ c ∈ injTuples M (t + 1), G c =
      ∑ c' ∈ injTuples M t, ∑ x ∈ (range M).filter (fun x => ∀ b, c' b ≠ x),
        G (Fin.snoc (α := fun _ => ℕ) c' x) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun c => (⟨Fin.init c, c (Fin.last t)⟩ : Σ _ : Fin t → ℕ, ℕ))
    (fun p => (Fin.snoc (α := fun _ => ℕ) p.1 p.2 : Fin (t + 1) → ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [mem_injTuples] at hc
    simp only [Finset.mem_sigma, mem_injTuples, Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨fun b => hc.1 _, fun a b hab => ?_⟩, hc.1 _, fun b hb => ?_⟩
    · exact Fin.castSucc_injective _ (hc.2 hab)
    · have := hc.2 (show c (Fin.castSucc b) = c (Fin.last t) from hb)
      exact absurd this (Fin.castSucc_lt_last b).ne
  · intro p hp
    simp only [Finset.mem_sigma, mem_injTuples, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    rw [mem_injTuples]
    refine ⟨fun b => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) b
      · simpa using h3
      · simpa using h1 i
    · intro a b
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => intro _; rfl
        | cast j => intro hh; simp at hh; exact absurd hh.symm (h4 j)
      | cast i =>
        induction b using Fin.lastCases with
        | last => intro hh; simp at hh; exact absurd hh (h4 i)
        | cast j => intro hh; simp at hh; exact congrArg Fin.castSucc (h2 hh)
  · intro c hc
    simp
  · intro p hp
    simp
  · intro c hc
    simp

/-- Merged function: multiply the `b₀`-th function by the last one. -/
def mergeF {t : ℕ} (f : Fin (t + 1) → ℕ → ℤ) (b₀ : Fin t) : Fin t → ℕ → ℤ :=
  fun b c => f (Fin.castSucc b) c * (if b = b₀ then f (Fin.last t) c else 1)

theorem sum_peel (M t : ℕ) (f : Fin (t + 1) → ℕ → ℤ) :
    ∑ c ∈ injTuples M (t + 1), ∏ b, f b (c b) =
      (∑ x ∈ range M, f (Fin.last t) x) *
          ∑ c' ∈ injTuples M t, ∏ b : Fin t, f (Fin.castSucc b) (c' b)
        - ∑ b₀ : Fin t, ∑ c' ∈ injTuples M t, ∏ b : Fin t, mergeF f b₀ b (c' b) := by
  rw [sum_injTuples_succ]
  have h1 : ∀ c' ∈ injTuples M t,
      ∑ x ∈ (range M).filter (fun x => ∀ b, c' b ≠ x),
        ∏ b, f b (Fin.snoc (α := fun _ => ℕ) c' x b) =
      (∏ b : Fin t, f (Fin.castSucc b) (c' b)) *
        ((∑ x ∈ range M, f (Fin.last t) x) - ∑ b₀ : Fin t, f (Fin.last t) (c' b₀)) := by
    intro c' hc'
    rw [mem_injTuples] at hc'
    have hfilter : (range M).filter (fun x => ∀ b, c' b ≠ x) = range M \ Finset.univ.image c' := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
        not_exists]
    have hsub : Finset.univ.image c' ⊆ range M := by
      intro x hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (hc'.1 b)
    have himg : ∑ x ∈ Finset.univ.image c', f (Fin.last t) x = ∑ b₀ : Fin t, f (Fin.last t) (c' b₀) :=
      Finset.sum_image fun a _ b _ h => hc'.2 h
    have hsd : ∑ x ∈ range M \ Finset.univ.image c', f (Fin.last t) x =
        (∑ x ∈ range M, f (Fin.last t) x) - ∑ x ∈ Finset.univ.image c', f (Fin.last t) x := by
      rw [eq_sub_iff_add_eq, Finset.sum_sdiff hsub]
    have hprod : ∀ x, ∏ b, f b (Fin.snoc (α := fun _ => ℕ) c' x b) =
        (∏ b : Fin t, f (Fin.castSucc b) (c' b)) * f (Fin.last t) x := by
      intro x
      rw [Fin.prod_univ_castSucc]
      simp
    simp_rw [hprod]
    rw [← Finset.mul_sum, hfilter, hsd, himg]
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ c' ∈ injTuples M t,
      (∏ b : Fin t, f (Fin.castSucc b) (c' b)) *
        ((∑ x ∈ range M, f (Fin.last t) x) - ∑ b₀ : Fin t, f (Fin.last t) (c' b₀)) =
      (∑ x ∈ range M, f (Fin.last t) x) * (∏ b : Fin t, f (Fin.castSucc b) (c' b)) -
        ∑ b₀ : Fin t, ∏ b : Fin t, mergeF f b₀ b (c' b) := by
    intro c' _
    rw [mul_sub, mul_comm (∏ b : Fin t, f (Fin.castSucc b) (c' b)), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b₀ _ => ?_
    have : ∀ b : Fin t, mergeF f b₀ b (c' b) =
        f (Fin.castSucc b) (c' b) * (if b = b₀ then f (Fin.last t) (c' b) else 1) := fun b => rfl
    simp_rw [this, Finset.prod_mul_distrib]
    simp [mul_comm]
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]

/-- **DS** (distinct column sums). For `t ≠ 0` functions `f b` with `IV (Ks b) (f b)`, `1 ≤ Ks b`,
`∑ Ks ≤ K`, the sum of `∏ b, f b (c b)` over injective tuples `c : Fin t → ℕ` with values `< M` is
divisible by `2 ^ tauC M K`. -/
theorem distinct_sum_dvd (M K : ℕ) (t : ℕ) (f : Fin t → ℕ → ℤ) (Ks : Fin t → ℕ)
    (hIV : ∀ b, IV (Ks b) (f b)) (hK1 : ∀ b, 1 ≤ Ks b) (hKs : ∑ b, Ks b ≤ K) (ht : t ≠ 0) :
    (2 : ℤ) ^ tauC M K ∣ ∑ c ∈ injTuples M t, ∏ b, f b (c b) := by
  induction t with
  | zero => exact absurd rfl ht
  | succ n ih =>
    rw [sum_peel]
    apply dvd_sub
    · apply Dvd.dvd.mul_right
      have hKl : Ks (Fin.last n) ≤ K :=
        le_trans (Finset.single_le_sum (f := Ks) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)) hKs
      have := IV_sum_dvd (M := M) (hIV (Fin.last n))
      exact (pow_dvd_pow 2 (tauC_mono (hK1 _) hKl)).trans this
    · apply Finset.dvd_sum
      intro b₀ _
      have hn : n ≠ 0 := Nat.pos_iff_ne_zero.1 (Fin.pos b₀)
      refine ih (mergeF f b₀)
        (fun b => Ks (Fin.castSucc b) + (if b = b₀ then Ks (Fin.last n) else 0)) ?_ ?_ ?_ hn
      · intro b
        by_cases hb : b = b₀
        · have e : mergeF f b₀ b = fun c => f (Fin.castSucc b) c * f (Fin.last n) c := by
            funext c; simp [mergeF, hb]
          rw [e, if_pos hb]
          exact IV_mul (hIV _) (hIV _)
        · have e : mergeF f b₀ b = f (Fin.castSucc b) := by
            funext c; simp [mergeF, hb]
          rw [e, if_neg hb, add_zero]
          exact hIV _
      · intro b
        have := hK1 (Fin.castSucc b)
        omega
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ b₀ (fun _ => Ks (Fin.last n))]
        rw [if_pos (Finset.mem_univ _)]
        have := Fin.sum_univ_castSucc Ks
        omega

/-! ### Lower-bound refinement (`lo`) -/

/-- `f` is an integer combination of `C(c, t)`, `lo ≤ t ≤ K`. -/
def IVL (lo K : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ α : ℕ → ℤ, ∀ c, f c = ∑ t ∈ Finset.Icc lo K, α t * (c.choose t : ℤ)

/-- `min_{lo ≤ t ≤ K} v₂ C(M, t+1)`, and `0` if `K < lo`. -/
noncomputable def tauCL (M lo K : ℕ) : ℕ :=
  if h : lo ≤ K then
    (Finset.Icc lo K).inf' ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, h⟩⟩ (fun t => padicValNat 2 (M.choose (t + 1)))
  else 0

theorem tauCL_le {M lo K t : ℕ} (h1 : lo ≤ t) (hK : t ≤ K) :
    tauCL M lo K ≤ padicValNat 2 (M.choose (t + 1)) := by
  unfold tauCL
  rw [dif_pos (le_trans h1 hK)]
  exact Finset.inf'_le _ (Finset.mem_Icc.2 ⟨h1, hK⟩)

theorem tauCL_mono {M lo lo' K K' : ℕ} (hl : lo ≤ lo') (h1 : lo' ≤ K) (hK : K ≤ K') :
    tauCL M lo K' ≤ tauCL M lo' K := by
  have e : tauCL M lo' K = (Finset.Icc lo' K).inf' ⟨lo', Finset.mem_Icc.2 ⟨le_rfl, h1⟩⟩
      (fun t => padicValNat 2 (M.choose (t + 1))) := by
    unfold tauCL; rw [dif_pos h1]
  rw [e]
  exact Finset.le_inf' _ _ fun t ht =>
    tauCL_le (le_trans hl (Finset.mem_Icc.1 ht).1) (le_trans (Finset.mem_Icc.1 ht).2 hK)

theorem IVL_weaken {lo lo0 K : ℕ} {f : ℕ → ℤ} (h : IVL lo K f) (hl : lo0 ≤ lo) : IVL lo0 K f := by
  obtain ⟨α, hα⟩ := h
  refine ⟨fun t => if lo ≤ t then α t else 0, fun c => ?_⟩
  rw [hα c]
  have : Finset.Icc lo K = (Finset.Icc lo0 K).filter (fun t => lo ≤ t) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [this, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hh : lo ≤ t <;> simp [hh]

theorem IVL_to_sup {lo K : ℕ} {f : ℕ → ℤ} (hlo : 1 ≤ lo) (h : IVL lo K f) :
    ∃ α : ℕ → ℤ, (∀ t, t < lo → α t = 0) ∧ ∀ c, f c = ∑ t ∈ Finset.Icc 1 K, α t * (c.choose t : ℤ) := by
  obtain ⟨α, hα⟩ := h
  refine ⟨fun t => if lo ≤ t then α t else 0, fun t ht => by simp [not_le.2 ht], fun c => ?_⟩
  rw [hα c]
  have : Finset.Icc lo K = (Finset.Icc 1 K).filter (fun t => lo ≤ t) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [this, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hh : lo ≤ t <;> simp [hh]

theorem sup_to_IVL {lo K : ℕ} {f : ℕ → ℤ} (hlo : 1 ≤ lo) (α : ℕ → ℤ) (hs : ∀ t, t < lo → α t = 0)
    (h : ∀ c, f c = ∑ t ∈ Finset.Icc 1 K, α t * (c.choose t : ℤ)) : IVL lo K f := by
  refine ⟨α, fun c => ?_⟩
  rw [h c]
  symm
  apply Finset.sum_subset
  · intro t; simp only [Finset.mem_Icc]; omega
  · intro t ht hnt
    have : t < lo := by simp only [Finset.mem_Icc] at ht hnt; omega
    rw [hs t this, zero_mul]

theorem IV_mul_sup {lo lo' K L : ℕ} {f g : ℕ → ℤ} (α β : ℕ → ℤ)
    (hαs : ∀ t, t < lo → α t = 0) (hβs : ∀ t, t < lo' → β t = 0)
    (hα : ∀ c, f c = ∑ t ∈ Finset.Icc 1 K, α t * (c.choose t : ℤ))
    (hβ : ∀ c, g c = ∑ t ∈ Finset.Icc 1 L, β t * (c.choose t : ℤ)) :
    ∃ γ : ℕ → ℤ, (∀ s, s < max lo lo' → γ s = 0) ∧
      ∀ c, f c * g c = ∑ s ∈ Icc 1 (K + L), γ s * (c.choose s : ℤ) := by
  refine ⟨fun s => ∑ k ∈ Icc 1 K, ∑ l ∈ Icc 1 L, ∑ ij ∈ antidiagonal l,
    if k + ij.1 = s then
      α k * β l * (((k + ij.1).choose k * k.choose ij.2 : ℕ) : ℤ) else 0, ?_, fun c => ?_⟩
  · intro s hs
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l hl =>
      Finset.sum_eq_zero fun ij hij => ?_
    split_ifs with he
    · have hk' := Finset.mem_Icc.1 hk
      have hl' := Finset.mem_Icc.1 hl
      have hij' := HasAntidiagonal.mem_antidiagonal.1 hij
      by_cases hka : k < lo
      · rw [hαs k hka]; simp
      by_cases hlb : l < lo'
      · rw [hβs l hlb]; simp
      by_cases hsl : l ≤ s
      · exfalso; rw [lt_max_iff] at hs; omega
      · have : k < ij.2 := by omega
        rw [Nat.choose_eq_zero_of_lt this]; simp
    · rfl
  have hswap : ∀ k ∈ Icc 1 K, ∀ l ∈ Icc 1 L, ∀ ij ∈ antidiagonal l,
      ∑ s ∈ Icc 1 (K + L), (if k + ij.1 = s then
        α k * β l * (((k + ij.1).choose k * k.choose ij.2 : ℕ) : ℤ) else 0) * (c.choose s : ℤ) =
      α k * β l * (((k + ij.1).choose k * k.choose ij.2 : ℕ) : ℤ) * (c.choose (k + ij.1) : ℤ) := by
    intro k hk l hl ij hij
    have hk' := Finset.mem_Icc.1 hk
    have hl' := Finset.mem_Icc.1 hl
    have hij' := HasAntidiagonal.mem_antidiagonal.1 hij
    have hmem : k + ij.1 ∈ Icc 1 (K + L) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq (Icc 1 (K + L)) (k + ij.1)
      (fun s => α k * β l * (((k + ij.1).choose k * k.choose ij.2 : ℕ) : ℤ) * (c.choose s : ℤ))]
    rw [if_pos hmem]
  calc f c * g c
      = (∑ k ∈ Icc 1 K, α k * (c.choose k : ℤ)) * (∑ l ∈ Icc 1 L, β l * (c.choose l : ℤ)) := by
        rw [hα c, hβ c]
    _ = ∑ k ∈ Icc 1 K, ∑ l ∈ Icc 1 L, α k * β l * ((c.choose k : ℤ) * (c.choose l : ℤ)) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = ∑ k ∈ Icc 1 K, ∑ l ∈ Icc 1 L, ∑ ij ∈ antidiagonal l,
          α k * β l * (((k + ij.1).choose k * k.choose ij.2 : ℕ) : ℤ) *
            (c.choose (k + ij.1) : ℤ) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        have h := choose_mul_choose_expand c k l
        have h' : (c.choose k : ℤ) * (c.choose l : ℤ) = ((∑ ij ∈ antidiagonal l,
            c.choose (k + ij.1) * ((k + ij.1).choose k * k.choose ij.2) : ℕ) : ℤ) := by
          rw [← h]; push_cast; ring
        rw [h', Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ij _ => ?_
        push_cast
        ring
    _ = ∑ k ∈ Icc 1 K, ∑ l ∈ Icc 1 L, ∑ ij ∈ antidiagonal l, ∑ s ∈ Icc 1 (K + L),
          (if k + ij.1 = s then
            α k * β l * (((k + ij.1).choose k * k.choose ij.2 : ℕ) : ℤ) else 0) * (c.choose s : ℤ) := by
        refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl =>
          Finset.sum_congr rfl fun ij hij => ?_
        exact (hswap k hk l hl ij hij).symm
    _ = ∑ s ∈ Icc 1 (K + L), (∑ k ∈ Icc 1 K, ∑ l ∈ Icc 1 L, ∑ ij ∈ antidiagonal l,
          if k + ij.1 = s then
            α k * β l * (((k + ij.1).choose k * k.choose ij.2 : ℕ) : ℤ) else 0) *
          (c.choose s : ℤ) := by
        simp_rw [Finset.sum_mul]
        exact (swap4 _ _ _ _).symm

theorem IVL_mul {lo lo' K L : ℕ} {f g : ℕ → ℤ} (hlo : 1 ≤ lo) (hlo' : 1 ≤ lo')
    (hf : IVL lo K f) (hg : IVL lo' L g) :
    IVL (max lo lo') (K + L) (fun c => f c * g c) := by
  obtain ⟨α, hαs, hα⟩ := IVL_to_sup hlo hf
  obtain ⟨β, hβs, hβ⟩ := IVL_to_sup hlo' hg
  obtain ⟨γ, hγs, hγ⟩ := IV_mul_sup α β hαs hβs hα hβ
  exact sup_to_IVL (le_trans hlo (le_max_left _ _)) γ hγs hγ

theorem IVL_sum_dvd {M lo K : ℕ} {f : ℕ → ℤ} (h : IVL lo K f) :
    (2 : ℤ) ^ tauCL M lo K ∣ ∑ c ∈ range M, f c := by
  obtain ⟨α, hα⟩ := h
  have hs : ∑ c ∈ range M, f c = ∑ t ∈ Icc lo K, α t * (M.choose (t + 1) : ℤ) := by
    simp_rw [hα]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, sum_choose_range]
  rw [hs]
  apply Finset.dvd_sum
  intro t ht
  rw [Finset.mem_Icc] at ht
  apply Dvd.dvd.mul_left
  have h1 : (2 : ℤ) ^ tauCL M lo K ∣ (2 : ℤ) ^ padicValNat 2 (M.choose (t + 1)) :=
    pow_dvd_pow 2 (tauCL_le ht.1 ht.2)
  have h2 : (2 : ℤ) ^ padicValNat 2 (M.choose (t + 1)) ∣ (M.choose (t + 1) : ℤ) := by
    exact_mod_cast (pow_padicValNat_dvd : 2 ^ padicValNat 2 (M.choose (t + 1)) ∣ M.choose (t + 1))
  exact h1.trans h2

/-- **DS** with a common lower index `lo ≥ 1`. -/
theorem distinct_sum_dvd_lo (M K lo : ℕ) (hlo : 1 ≤ lo) (t : ℕ) (f : Fin t → ℕ → ℤ)
    (Ks : Fin t → ℕ)
    (hIV : ∀ b, IVL lo (Ks b) (f b)) (hK1 : ∀ b, lo ≤ Ks b) (hKs : ∑ b, Ks b ≤ K) (ht : t ≠ 0) :
    (2 : ℤ) ^ tauCL M lo K ∣ ∑ c ∈ injTuples M t, ∏ b, f b (c b) := by
  induction t with
  | zero => exact absurd rfl ht
  | succ n ih =>
    rw [sum_peel]
    apply dvd_sub
    · apply Dvd.dvd.mul_right
      have hKl : Ks (Fin.last n) ≤ K :=
        le_trans (Finset.single_le_sum (f := Ks) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)) hKs
      have := IVL_sum_dvd (M := M) (hIV (Fin.last n))
      exact (pow_dvd_pow 2 (tauCL_mono le_rfl (hK1 _) hKl)).trans this
    · apply Finset.dvd_sum
      intro b₀ _
      have hn : n ≠ 0 := Nat.pos_iff_ne_zero.1 (Fin.pos b₀)
      refine ih (mergeF f b₀)
        (fun b => Ks (Fin.castSucc b) + (if b = b₀ then Ks (Fin.last n) else 0)) ?_ ?_ ?_ hn
      · intro b
        by_cases hb : b = b₀
        · have e : mergeF f b₀ b = fun c => f (Fin.castSucc b) c * f (Fin.last n) c := by
            funext c; simp [mergeF, hb]
          rw [e, if_pos hb]
          have := IVL_mul hlo hlo (hIV (Fin.castSucc b)) (hIV (Fin.last n))
          rwa [max_self] at this
        · have e : mergeF f b₀ b = f (Fin.castSucc b) := by
            funext c; simp [mergeF, hb]
          rw [e, if_neg hb, add_zero]
          exact hIV _
      · intro b
        have := hK1 (Fin.castSucc b)
        omega
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ b₀ (fun _ => Ks (Fin.last n))]
        rw [if_pos (Finset.mem_univ _)]
        have := Fin.sum_univ_castSucc Ks
        omega

end KrawDev
