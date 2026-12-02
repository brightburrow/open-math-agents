import OMAReductions.R_oeis_a397445_R1_H1_R1_H2_R1

-- Step oeis-a397445.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a397445.R1.H1.R1.H2.R1
-- Credit: @brightburrow

/-!
`per K_n ≠ 0` for `n = 4m` with `32 ∣ n` (`8 ∣ m`), `n` not a power of 2, under the weight condition and the cap
`v₂(n - t) ≤ 3t/4 + 3` (`t ≡ 0 mod 8`, `16 ≤ t < n`), by the half-matrix 2-adic regrouping of
`oeis-a397445.R1.H1.R1.H1.R1.H1` extended to even `m`.

Rows: the exact row gain `v₂ Rn ≥ v₂ C(n-1, 2i) + k + (k mod 2) - v₂ C(n-1, k)` for label `k`. Columns: placements are
regrouped by column shape and summed exactly over injective column tuples, using `Σ_{c<2m} C(c, t) = C(2m, t+1)` and
closure of `ℤ`-combinations of `C(c, t)` (`lo ≤ t ≤ K`) under products, which gives `2^τ` with
`τ = min_{lo ≤ t ≤ K} v₂ C(2m, t+1)`. This recovers the `v₂ m` that a termwise bound loses. The margin
`E + Σ(gK − 2) + τ ≥ 1` follows from a relaxed form of the odd-`m` core inequalities (via `m − 1`) plus a row/τ
estimate. The leading all-zero term has valuation exactly `V`.
-/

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

/-!
# KrawDev: shared definitions for the half-matrix 2-adic proof

Target family: `n = 4 * m` with `m = 2 ^ b - 1`, i.e. `n = 2 ^ (b + 2) - 4` (12, 28, 60, ...).
Paper proof: https://claude.ai/artifact/Bq6Ym7mQJx1cbMALNBkR17 (section Proved on paper).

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
# Row gain: a refined divisibility of `Rn` for even rows
-/

namespace KrawDev

/-- Row gain: for even `i` and `1 ≤ k ≤ i ≤ n - 1`, `Rn n i k` is divisible by
`2 ^ (v₂ C(n-1,i) + k + k%2 - v₂ C(n-1,k))`. -/
theorem Rn_gain (n i k : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) (hin : i ≤ n - 1) (hi : i % 2 = 0) :
    (2 : ℤ) ^ (padicValNat 2 ((n - 1).choose i) + k + k % 2 - padicValNat 2 ((n - 1).choose k)) ∣
      Rn n i k := by
  unfold Rn
  rw [if_pos hki]
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = n - 1 := ⟨_, rfl⟩
  rw [← hμdef] at hin ⊢
  have hkμ : k ≤ μ := le_trans hki hin
  obtain ⟨r, hr⟩ : ∃ r, i = 2 * r := ⟨i / 2, by omega⟩
  have hcm := Nat.choose_mul (n := μ) (k := i) (s := k) hki
  have hA : μ.choose i ≠ 0 := (Nat.choose_pos hin).ne'
  have hB : i.choose k ≠ 0 := (Nat.choose_pos hki).ne'
  have hC : μ.choose k ≠ 0 := (Nat.choose_pos hkμ).ne'
  have hD : (μ - k).choose (i - k) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hv := congrArg (padicValNat 2) hcm
  rw [padicValNat.mul hA hB, padicValNat.mul hC hD] at hv
  have hodd : k % 2 ≤ padicValNat 2 (i.choose k) := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · omega
    · rw [h]
      refine one_le_padicValNat_of_dvd hB ?_
      rw [hr]; exact two_dvd_choose_even_odd r k h
  have hle : padicValNat 2 (μ.choose i) + k + k % 2 - padicValNat 2 (μ.choose k) ≤
      k + padicValNat 2 ((μ - k).choose (i - k)) := by
    omega
  have hnat : 2 ^ (padicValNat 2 (μ.choose i) + k + k % 2 - padicValNat 2 (μ.choose k)) ∣
      2 ^ k * (μ - k).choose (i - k) := by
    refine dvd_trans (pow_dvd_pow 2 hle) ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ pow_padicValNat_dvd
  have hint : (2 : ℤ) ^ (padicValNat 2 (μ.choose i) + k + k % 2 - padicValNat 2 (μ.choose k)) ∣
      (2 : ℤ) ^ k * (((μ - k).choose (i - k) : ℕ) : ℤ) := by
    exact_mod_cast Int.natCast_dvd_natCast.mpr hnat
  have hneg : (-2 : ℤ) ^ k = (-1) ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [hneg, mul_assoc]
  exact dvd_mul_of_dvd_right hint _

private lemma ds2 (x : ℕ) : (Nat.digits 2 x).sum = x % 2 + (Nat.digits 2 (x / 2)).sum := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [Nat.digits_def' (by norm_num) hx]; simp

private lemma ds4 (x : ℕ) :
    (Nat.digits 2 x).sum = x % 2 + (x / 2) % 2 + (Nat.digits 2 (x / 4)).sum := by
  rw [ds2 x, ds2 (x / 2)]
  have : x / 2 / 2 = x / 4 := by omega
  rw [this]; ring

private lemma kummer2 (N k : ℕ) (hk : k ≤ N) :
    padicValNat 2 (N.choose k) =
      (Nat.digits 2 k).sum + (Nat.digits 2 (N - k)).sum - (Nat.digits 2 N).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (k := k) (n := N - k)
  rw [Nat.sub_add_cancel hk] at h
  simpa using h

theorem v2_choose_four_mul_sub_one (m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ 4 * m - 1) :
    padicValNat 2 ((4 * m - 1).choose k) = padicValNat 2 ((m - 1).choose (k / 4)) := by
  have hq : k / 4 ≤ m - 1 := by omega
  rw [kummer2 _ _ hk, kummer2 _ _ hq]
  have e1 := ds4 k
  have e2 := ds4 (4 * m - 1 - k)
  have e3 := ds4 (4 * m - 1)
  have f1 : (4 * m - 1 - k) / 4 = m - 1 - k / 4 := by omega
  have f2 : (4 * m - 1) / 4 = m - 1 := by omega
  rw [f1] at e2
  rw [f2] at e3
  omega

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

For finite families `x ∈ X`, `y ∈ Y` with used column sets `I x`, `J y ⊆ Fin (2m)`:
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
# EF. The even family: `n = 4m`, `m` even

Mirror of `GenFamily.lean`. Rows: `prod_Rn_gain_even` (gain `gK k = k + k % 2 - v₂ C(4m-1, k)` per
labelled row, needing only the weak weight condition `v₂ C(4m-1, k) ≤ k + k % 2`). Columns:
`col_bound_even` groups the `(ψ, φ)` double sum by `(|img ψ|, |img φ|)` and uses `shape_sum_dvd`; the
arithmetic is the hypothesis `harith`. Assembly: `permanent_ne_zero_even`.
-/

namespace KrawDev

open Finset

/-- Row gain exponent for a label `k`. -/
def gK (m k : ℕ) : ℕ := k + k % 2 - padicValNat 2 ((4 * m - 1).choose k)

theorem prod_Rn_gain_even (m : ℕ)
    (hwt : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 → padicValNat 2 ((4 * m - 1).choose k) ≤ k + k % 2)
    (h : Fin (2 * m) → ℕ) :
    (2 : ℤ) ^ ((∑ i : Fin (2 * m), padicValNat 2 ((4 * m - 1).choose (2 * i.val))) +
        ∑ i ∈ supp h, gK m (h i)) ∣
      ∏ i : Fin (2 * m), Rn (4 * m) (2 * i.val) (h i) := by
  have hexp : (∑ i : Fin (2 * m), padicValNat 2 ((4 * m - 1).choose (2 * i.val))) +
        ∑ i ∈ supp h, gK m (h i) =
      ∑ i : Fin (2 * m), (padicValNat 2 ((4 * m - 1).choose (2 * i.val)) +
        if h i ≠ 0 then gK m (h i) else 0) := by
    rw [Finset.sum_add_distrib]
    congr 1
    simp only [supp, Finset.sum_filter]
  rw [hexp, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  by_cases hi : h i = 0
  · simp only [hi, ne_eq, not_true_eq_false, if_false, add_zero, Rn_zero]
    exact_mod_cast Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
  · simp only [hi, ne_eq, not_false_eq_true, if_true]
    have hk : 1 ≤ h i := Nat.one_le_iff_ne_zero.mpr hi
    by_cases hk2 : h i ≤ 2 * i.val
    · have hin : 2 * i.val ≤ 4 * m - 1 := by have := i.isLt; omega
      have hw := hwt (h i) hk (by omega)
      have := Rn_gain (4 * m) (2 * i.val) (h i) hk hk2 hin (by omega)
      refine dvd_trans (pow_dvd_pow 2 ?_) this
      unfold gK
      omega
    · unfold Rn
      rw [if_neg hk2]
      exact dvd_zero _

private lemma two_pow_val_dvd_ev (n : ℕ) : ∃ k : ℤ, (n : ℤ) = 2 ^ padicValNat 2 n * k := by
  obtain ⟨k, hk⟩ := (pow_padicValNat_dvd : 2 ^ padicValNat 2 n ∣ n)
  exact ⟨k, by exact_mod_cast hk⟩

private lemma img_card_le_ev {m : ℕ} {h : Fin (2 * m) → ℕ} (ψ : (supp h) → Fin (2 * m)) :
    (img ψ).card ≤ (supp h).card := by
  unfold img
  exact card_image_le.trans (by simp)

private lemma supp_card_le_two_img_ev {m : ℕ} {h : Fin (2 * m) → ℕ} (ψ : (supp h) → Fin (2 * m))
    (hψ : ψ ∈ Adm h) : (supp h).card ≤ 2 * (img ψ).card := by
  simp only [Adm, mem_filter, mem_univ, true_and] at hψ
  have hc := card_eq_sum_card_image ψ (univ : Finset (supp h))
  calc (supp h).card = (univ : Finset (supp h)).card := by simp
    _ = ∑ c ∈ univ.image ψ, (univ.filter fun i => ψ i = c).card := hc
    _ ≤ ∑ _c ∈ univ.image ψ, 2 := sum_le_sum fun c _ => hψ c
    _ = 2 * (img ψ).card := by rw [sum_const, smul_eq_mul, mul_comm]; rfl

/-- The `(j, j')`-group of the double sum: constant prefactor times the shape sum. -/
theorem inner_sum_eq (m : ℕ) (h g : Fin (2 * m) → ℕ) (j j' : ℕ) :
    ∑ ψ ∈ (Adm h).filter (fun ψ => (img ψ).card = j),
      ∑ φ ∈ (Adm g).filter (fun φ => (img φ).card = j'),
        (if Disjoint (img ψ) (img φ) ∧ (img ψ).card ≤ m ∧ (img φ).card ≤ m then
          ((2 : ℤ) ^ (img ψ).card * (((2 * m - (supp h).card).factorial : ℕ) : ℤ) * wt h ψ) *
          ((2 : ℤ) ^ (img φ).card * (((2 * m - (supp g).card).factorial : ℕ) : ℤ) * wt g φ) *
            (((2 * m - (img ψ).card - (img φ).card).choose (m - (img ψ).card) : ℕ) : ℤ)
        else 0) =
    if j ≤ m ∧ j' ≤ m then
      ((2 : ℤ) ^ j * (((2 * m - (supp h).card).factorial : ℕ) : ℤ) *
          ((2 : ℤ) ^ j' * (((2 * m - (supp g).card).factorial : ℕ) : ℤ)) *
          (((2 * m - j - j').choose (m - j) : ℕ) : ℤ)) *
        ∑ ψ ∈ (Adm h).filter (fun ψ => (img ψ).card = j),
          ∑ φ ∈ (Adm g).filter (fun φ => (img φ).card = j' ∧ Disjoint (img ψ) (img φ)),
            wt h ψ * wt g φ
    else 0 := by
  split_ifs with hjm
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ hψ => ?_
    have hj : (img ψ).card = j := (Finset.mem_filter.1 hψ).2
    have key : ∀ φ ∈ (Adm g).filter (fun φ => (img φ).card = j'),
        (if Disjoint (img ψ) (img φ) ∧ (img ψ).card ≤ m ∧ (img φ).card ≤ m then
          ((2 : ℤ) ^ (img ψ).card * (((2 * m - (supp h).card).factorial : ℕ) : ℤ) * wt h ψ) *
          ((2 : ℤ) ^ (img φ).card * (((2 * m - (supp g).card).factorial : ℕ) : ℤ) * wt g φ) *
            (((2 * m - (img ψ).card - (img φ).card).choose (m - (img ψ).card) : ℕ) : ℤ)
        else 0) =
        if Disjoint (img ψ) (img φ) then
          ((2 : ℤ) ^ j * (((2 * m - (supp h).card).factorial : ℕ) : ℤ) *
            ((2 : ℤ) ^ j' * (((2 * m - (supp g).card).factorial : ℕ) : ℤ)) *
            (((2 * m - j - j').choose (m - j) : ℕ) : ℤ)) * (wt h ψ * wt g φ) else 0 := by
      intro φ hφ
      have hj' : (img φ).card = j' := (Finset.mem_filter.1 hφ).2
      rw [hj, hj']
      by_cases hd : Disjoint (img ψ) (img φ)
      · simp only [hd, true_and, hjm.1, hjm.2, and_self, if_true]
        ring
      · simp [hd]
    rw [Finset.sum_congr rfl key, ← Finset.sum_filter, Finset.filter_filter, ← Finset.mul_sum]
  · apply Finset.sum_eq_zero
    intro ψ hψ
    apply Finset.sum_eq_zero
    intro φ hφ
    have hj : (img ψ).card = j := (Finset.mem_filter.1 hψ).2
    have hj' : (img φ).card = j' := (Finset.mem_filter.1 hφ).2
    rw [if_neg]
    rintro ⟨_, h1, h2⟩
    exact hjm ⟨hj ▸ h1, hj' ▸ h2⟩

theorem col_bound_even (m : ℕ) (h g : Fin (2 * m) → ℕ)
    (hne : (supp h).Nonempty ∨ (supp g).Nonempty)
    (harith : ∀ j j' : ℕ, j ≤ (supp h).card → (supp h).card ≤ 2 * j → j' ≤ (supp g).card →
      (supp g).card ≤ 2 * j' → 1 ≤ j + j' → j ≤ m → j' ≤ m →
      2 * padicValNat 2 ((2 * m).factorial) + s2 m + 1 ≤
        (∑ i ∈ supp h, gK m (h i)) + (∑ i ∈ supp g, gK m (g i)) + j + j' +
        padicValNat 2 ((2 * m - (supp h).card).factorial) +
        padicValNat 2 ((2 * m - (supp g).card).factorial) +
        padicValNat 2 ((2 * m - j - j').choose (m - j)) + tauC (2 * m) (∑ i, h i + ∑ i, g i)) :
    (2 : ℤ) ^ (2 * padicValNat 2 ((2 * m).factorial) + s2 m + 1) ∣
      (2 : ℤ) ^ ((∑ i ∈ supp h, gK m (h i)) + ∑ i ∈ supp g, gK m (g i)) *
        ∑ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
          N S h * N Sᶜ g := by
  have hrw : ∑ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
      N S h * N Sᶜ g =
      ∑ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
        (∑ ψ ∈ (Adm h).filter (fun ψ => img ψ ⊆ S),
          (2 : ℤ) ^ (img ψ).card * (((2 * m - (supp h).card).factorial : ℕ) : ℤ) * wt h ψ) *
        (∑ φ ∈ (Adm g).filter (fun φ => img φ ⊆ Sᶜ),
          (2 : ℤ) ^ (img φ).card * (((2 * m - (supp g).card).factorial : ℕ) : ℤ) * wt g φ) := by
    apply sum_congr rfl
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    have hSc : Sᶜ.card = m := by rw [card_compl, Fintype.card_fin]; omega
    rw [N_eq_sum_Adm m S hS h, N_eq_sum_Adm m Sᶜ hSc g]
  rw [hrw, sum_halves_eq (Adm h) (Adm g) (fun ψ => img ψ) (fun φ => img φ)
    (fun ψ => (2 : ℤ) ^ (img ψ).card * (((2 * m - (supp h).card).factorial : ℕ) : ℤ) * wt h ψ)
    (fun φ => (2 : ℤ) ^ (img φ).card * (((2 * m - (supp g).card).factorial : ℕ) : ℤ) * wt g φ)]
  -- regroup by `(|img ψ|, |img φ|)`
  have hgroup : ∀ F : ((supp h) → Fin (2 * m)) → ((supp g) → Fin (2 * m)) → ℤ,
      ∑ ψ ∈ Adm h, ∑ φ ∈ Adm g, F ψ φ =
        ∑ j ∈ range ((supp h).card + 1), ∑ j' ∈ range ((supp g).card + 1),
          ∑ ψ ∈ (Adm h).filter (fun ψ => (img ψ).card = j),
            ∑ φ ∈ (Adm g).filter (fun φ => (img φ).card = j'), F ψ φ := by
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to (s := Adm h) (t := range ((supp h).card + 1))
      (g := fun ψ => (img ψ).card)
      (fun ψ _ => Finset.mem_range.2 (Nat.lt_succ_of_le (img_card_le_ev ψ)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : ∀ ψ : (supp h) → Fin (2 * m), ∑ φ ∈ Adm g, F ψ φ =
        ∑ j' ∈ range ((supp g).card + 1), ∑ φ ∈ (Adm g).filter (fun φ => (img φ).card = j'),
          F ψ φ := fun ψ =>
      (Finset.sum_fiberwise_of_maps_to (s := Adm g) (t := range ((supp g).card + 1))
        (g := fun φ => (img φ).card)
        (fun φ _ => Finset.mem_range.2 (Nat.lt_succ_of_le (img_card_le_ev φ))) _).symm
    simp_rw [h2]
    rw [Finset.sum_comm]
  rw [hgroup, Finset.mul_sum]
  apply Finset.dvd_sum
  intro j _
  rw [Finset.mul_sum]
  apply Finset.dvd_sum
  intro j' _
  rw [inner_sum_eq m h g j j']
  split_ifs with hjm
  swap
  · simp
  by_cases hconds : (supp h).card ≤ 2 * j ∧ j ≤ (supp h).card ∧ (supp g).card ≤ 2 * j' ∧
      j' ≤ (supp g).card
  · obtain ⟨hc1, hc2, hc3, hc4⟩ := hconds
    have hj1 : 1 ≤ j + j' := by
      rcases hne with hne | hne
      · have := Finset.card_pos.mpr hne; omega
      · have := Finset.card_pos.mpr hne; omega
    obtain ⟨s0, hs0⟩ := shape_sum_dvd m h g j j' hj1
    obtain ⟨k1, hk1⟩ := two_pow_val_dvd_ev (2 * m - (supp h).card).factorial
    obtain ⟨k2, hk2⟩ := two_pow_val_dvd_ev (2 * m - (supp g).card).factorial
    obtain ⟨k3, hk3⟩ := two_pow_val_dvd_ev ((2 * m - j - j').choose (m - j))
    have hle := harith j j' hc2 hc1 hc4 hc3 hj1 hjm.1 hjm.2
    rw [hs0, hk1, hk2, hk3]
    set G := (∑ i ∈ supp h, gK m (h i)) + ∑ i ∈ supp g, gK m (g i)
    set e1 := padicValNat 2 (2 * m - (supp h).card).factorial
    set e2 := padicValNat 2 (2 * m - (supp g).card).factorial
    set e3 := padicValNat 2 ((2 * m - j - j').choose (m - j))
    set τ := tauC (2 * m) (∑ i, h i + ∑ i, g i)
    have : (2 : ℤ) ^ G * ((2 ^ j * (2 ^ e1 * k1) * (2 ^ j' * (2 ^ e2 * k2)) * (2 ^ e3 * k3)) *
        (2 ^ τ * s0)) = (2 : ℤ) ^ (G + j + j' + e1 + e2 + e3 + τ) * (k1 * k2 * k3 * s0) := by
      simp only [pow_add]; ring
    rw [this]
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 hle) _
  · have h0 : ∑ ψ ∈ (Adm h).filter (fun ψ => (img ψ).card = j),
        ∑ φ ∈ (Adm g).filter (fun φ => (img φ).card = j' ∧ Disjoint (img ψ) (img φ)),
          wt h ψ * wt g φ = 0 := by
      refine Finset.sum_eq_zero fun ψ hψ => Finset.sum_eq_zero fun φ hφ => ?_
      exfalso
      apply hconds
      have h1 := Finset.mem_filter.1 hψ
      have h2 := Finset.mem_filter.1 hφ
      have a1 := supp_card_le_two_img_ev ψ h1.1
      have a2 := supp_card_le_two_img_ev φ h2.1
      have b1 := img_card_le_ev ψ
      have b2 := img_card_le_ev φ
      rw [h1.2] at a1 b1
      rw [h2.2.1] at a2 b2
      exact ⟨a1, b1, a2, b2⟩
    rw [h0]; simp

theorem col_bound_even_lo (m : ℕ) (h g : Fin (2 * m) → ℕ) (lo : ℕ) (hlo1 : 1 ≤ lo)
    (hloh : ∀ i, h i ≠ 0 → lo ≤ h i) (hlog : ∀ i, g i ≠ 0 → lo ≤ g i)
    (hne : (supp h).Nonempty ∨ (supp g).Nonempty)
    (harith : ∀ j j' : ℕ, j ≤ (supp h).card → (supp h).card ≤ 2 * j → j' ≤ (supp g).card →
      (supp g).card ≤ 2 * j' → 1 ≤ j + j' → j ≤ m → j' ≤ m →
      2 * padicValNat 2 ((2 * m).factorial) + s2 m + 1 ≤
        (∑ i ∈ supp h, gK m (h i)) + (∑ i ∈ supp g, gK m (g i)) + j + j' +
        padicValNat 2 ((2 * m - (supp h).card).factorial) +
        padicValNat 2 ((2 * m - (supp g).card).factorial) +
        padicValNat 2 ((2 * m - j - j').choose (m - j)) + tauCL (2 * m) lo (∑ i, h i + ∑ i, g i)) :
    (2 : ℤ) ^ (2 * padicValNat 2 ((2 * m).factorial) + s2 m + 1) ∣
      (2 : ℤ) ^ ((∑ i ∈ supp h, gK m (h i)) + ∑ i ∈ supp g, gK m (g i)) *
        ∑ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
          N S h * N Sᶜ g := by
  have hrw : ∑ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
      N S h * N Sᶜ g =
      ∑ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
        (∑ ψ ∈ (Adm h).filter (fun ψ => img ψ ⊆ S),
          (2 : ℤ) ^ (img ψ).card * (((2 * m - (supp h).card).factorial : ℕ) : ℤ) * wt h ψ) *
        (∑ φ ∈ (Adm g).filter (fun φ => img φ ⊆ Sᶜ),
          (2 : ℤ) ^ (img φ).card * (((2 * m - (supp g).card).factorial : ℕ) : ℤ) * wt g φ) := by
    apply sum_congr rfl
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    have hSc : Sᶜ.card = m := by rw [card_compl, Fintype.card_fin]; omega
    rw [N_eq_sum_Adm m S hS h, N_eq_sum_Adm m Sᶜ hSc g]
  rw [hrw, sum_halves_eq (Adm h) (Adm g) (fun ψ => img ψ) (fun φ => img φ)
    (fun ψ => (2 : ℤ) ^ (img ψ).card * (((2 * m - (supp h).card).factorial : ℕ) : ℤ) * wt h ψ)
    (fun φ => (2 : ℤ) ^ (img φ).card * (((2 * m - (supp g).card).factorial : ℕ) : ℤ) * wt g φ)]
  -- regroup by `(|img ψ|, |img φ|)`
  have hgroup : ∀ F : ((supp h) → Fin (2 * m)) → ((supp g) → Fin (2 * m)) → ℤ,
      ∑ ψ ∈ Adm h, ∑ φ ∈ Adm g, F ψ φ =
        ∑ j ∈ range ((supp h).card + 1), ∑ j' ∈ range ((supp g).card + 1),
          ∑ ψ ∈ (Adm h).filter (fun ψ => (img ψ).card = j),
            ∑ φ ∈ (Adm g).filter (fun φ => (img φ).card = j'), F ψ φ := by
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to (s := Adm h) (t := range ((supp h).card + 1))
      (g := fun ψ => (img ψ).card)
      (fun ψ _ => Finset.mem_range.2 (Nat.lt_succ_of_le (img_card_le_ev ψ)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : ∀ ψ : (supp h) → Fin (2 * m), ∑ φ ∈ Adm g, F ψ φ =
        ∑ j' ∈ range ((supp g).card + 1), ∑ φ ∈ (Adm g).filter (fun φ => (img φ).card = j'),
          F ψ φ := fun ψ =>
      (Finset.sum_fiberwise_of_maps_to (s := Adm g) (t := range ((supp g).card + 1))
        (g := fun φ => (img φ).card)
        (fun φ _ => Finset.mem_range.2 (Nat.lt_succ_of_le (img_card_le_ev φ))) _).symm
    simp_rw [h2]
    rw [Finset.sum_comm]
  rw [hgroup, Finset.mul_sum]
  apply Finset.dvd_sum
  intro j _
  rw [Finset.mul_sum]
  apply Finset.dvd_sum
  intro j' _
  rw [inner_sum_eq m h g j j']
  split_ifs with hjm
  swap
  · simp
  by_cases hconds : (supp h).card ≤ 2 * j ∧ j ≤ (supp h).card ∧ (supp g).card ≤ 2 * j' ∧
      j' ≤ (supp g).card
  · obtain ⟨hc1, hc2, hc3, hc4⟩ := hconds
    have hj1 : 1 ≤ j + j' := by
      rcases hne with hne | hne
      · have := Finset.card_pos.mpr hne; omega
      · have := Finset.card_pos.mpr hne; omega
    obtain ⟨s0, hs0⟩ := shape_sum_dvd_lo m h g lo hlo1 hloh hlog j j' hj1
    obtain ⟨k1, hk1⟩ := two_pow_val_dvd_ev (2 * m - (supp h).card).factorial
    obtain ⟨k2, hk2⟩ := two_pow_val_dvd_ev (2 * m - (supp g).card).factorial
    obtain ⟨k3, hk3⟩ := two_pow_val_dvd_ev ((2 * m - j - j').choose (m - j))
    have hle := harith j j' hc2 hc1 hc4 hc3 hj1 hjm.1 hjm.2
    rw [hs0, hk1, hk2, hk3]
    set G := (∑ i ∈ supp h, gK m (h i)) + ∑ i ∈ supp g, gK m (g i)
    set e1 := padicValNat 2 (2 * m - (supp h).card).factorial
    set e2 := padicValNat 2 (2 * m - (supp g).card).factorial
    set e3 := padicValNat 2 ((2 * m - j - j').choose (m - j))
    set τ := tauCL (2 * m) lo (∑ i, h i + ∑ i, g i)
    have : (2 : ℤ) ^ G * ((2 ^ j * (2 ^ e1 * k1) * (2 ^ j' * (2 ^ e2 * k2)) * (2 ^ e3 * k3)) *
        (2 ^ τ * s0)) = (2 : ℤ) ^ (G + j + j' + e1 + e2 + e3 + τ) * (k1 * k2 * k3 * s0) := by
      simp only [pow_add]; ring
    rw [this]
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 hle) _
  · have h0 : ∑ ψ ∈ (Adm h).filter (fun ψ => (img ψ).card = j),
        ∑ φ ∈ (Adm g).filter (fun φ => (img φ).card = j' ∧ Disjoint (img ψ) (img φ)),
          wt h ψ * wt g φ = 0 := by
      refine Finset.sum_eq_zero fun ψ hψ => Finset.sum_eq_zero fun φ hφ => ?_
      exfalso
      apply hconds
      have h1 := Finset.mem_filter.1 hψ
      have h2 := Finset.mem_filter.1 hφ
      have a1 := supp_card_le_two_img_ev ψ h1.1
      have a2 := supp_card_le_two_img_ev φ h2.1
      have b1 := img_card_le_ev ψ
      have b2 := img_card_le_ev φ
      rw [h1.2] at a1 b1
      rw [h2.2.1] at a2 b2
      exact ⟨a1, b1, a2, b2⟩
    rw [h0]; simp

private theorem lead_sum_ev (m : ℕ) :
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

private lemma padicValNat_prod_eq_ev {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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


/-- **EF4** The even family: `n = 4m`, `m ≥ 1`, with the weak weight condition `hwt` and the
arithmetic hypothesis `harith` (to be discharged by `EvenMargin.lean`). The leading term needs no
parity of `m`: `N_zero` and `padicValNat_centralBinom` hold for every `m`. -/
theorem permanent_ne_zero_even (m : ℕ) (hm1 : 1 ≤ m)
    (hwt : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 → padicValNat 2 ((4 * m - 1).choose k) ≤ k + k % 2)
    (harith : ∀ h g : Fin (2 * m) → ℕ, ((supp h).Nonempty ∨ (supp g).Nonempty) →
      ∀ j j' : ℕ, j ≤ (supp h).card → (supp h).card ≤ 2 * j → j' ≤ (supp g).card →
      (supp g).card ≤ 2 * j' → 1 ≤ j + j' → j ≤ m → j' ≤ m →
      2 * padicValNat 2 ((2 * m).factorial) + s2 m + 1 ≤
        (∑ i ∈ supp h, gK m (h i)) + (∑ i ∈ supp g, gK m (g i)) + j + j' +
        padicValNat 2 ((2 * m - (supp h).card).factorial) +
        padicValNat 2 ((2 * m - (supp g).card).factorial) +
        padicValNat 2 ((2 * m - j - j').choose (m - j)) + tauC (2 * m) (∑ i, h i + ∑ i, g i)) :
    (OMA.S_oeis_a397445.krawtchouk (4 * m)).permanent ≠ 0 := by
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
    obtain ⟨u, hu⟩ := prod_Rn_gain_even m hwt (fun i => (h i).val)
    obtain ⟨v, hv⟩ := prod_Rn_gain_even m hwt (fun i => (g i).val)
    obtain ⟨w, hw3⟩ := col_bound_even m (fun i => (h i).val) (fun i => (g i).val) hne
      (harith (fun i => (h i).val) (fun i => (g i).val) hne)
    refine ⟨u * v * w, ?_⟩
    have e1 : A h = 2 ^ (vC + ∑ i ∈ supp fun i => (h i).val, gK m ((h i).val)) * u := hu
    have e2 : A g = 2 ^ (vC + ∑ i ∈ supp fun i => (g i).val, gK m ((g i).val)) * v := hv
    simp only [hT]
    rw [e1, e2]
    have e3 := hw3
    calc (2 : ℤ) ^ (vC + ∑ i ∈ supp fun i => (h i).val, gK m ((h i).val)) * u *
          (2 ^ (vC + ∑ i ∈ supp fun i => (g i).val, gK m ((g i).val)) * v) *
          ∑ S ∈ F, N S (fun i => (h i).val) * N Sᶜ (fun i => (g i).val)
        = 2 ^ vC * 2 ^ vC * u * v * (2 ^ ((∑ i ∈ supp fun i => (h i).val, gK m ((h i).val)) +
            ∑ i ∈ supp fun i => (g i).val, gK m ((g i).val)) *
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
    have := lead_sum_ev m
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
      padicValNat_prod_eq_ev _ _ hCne, padicValNat_centralBinom, hV, hvC]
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


private theorem exists_min_label {m : ℕ} (h g : Fin (2 * m) → ℕ)
    (hne : (supp h).Nonempty ∨ (supp g).Nonempty) :
    ∃ lo : ℕ, 1 ≤ lo ∧ (∀ i, h i ≠ 0 → lo ≤ h i) ∧ (∀ i, g i ≠ 0 → lo ≤ g i) ∧
      ((∃ i, h i ≠ 0 ∧ lo = h i) ∨ (∃ i, g i ≠ 0 ∧ lo = g i)) := by
  classical
  set L : Finset ℕ := (supp h).image h ∪ (supp g).image g with hL
  have hLne : L.Nonempty := by
    rcases hne with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨h i, by simp only [hL, Finset.mem_union, Finset.mem_image]; exact Or.inl ⟨i, hi, rfl⟩⟩
    · exact ⟨g i, by simp only [hL, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨i, hi, rfl⟩⟩
  have hmem := Finset.min'_mem L hLne
  have hle : ∀ x ∈ L, L.min' hLne ≤ x := fun x hx => Finset.min'_le L x hx
  generalize L.min' hLne = lo at hmem hle
  simp only [hL, Finset.mem_union, Finset.mem_image, supp, Finset.mem_filter, Finset.mem_univ,
    true_and] at hmem hle
  refine ⟨lo, ?_, ?_, ?_, ?_⟩
  · rcases hmem with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
    · rw [← he]; omega
    · rw [← he]; omega
  · intro i hi
    exact hle _ (Or.inl ⟨i, hi, rfl⟩)
  · intro i hi
    exact hle _ (Or.inr ⟨i, hi, rfl⟩)
  · rcases hmem with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
    · exact Or.inl ⟨i, hi, he.symm⟩
    · exact Or.inr ⟨i, hi, he.symm⟩

/-- **EF4** The even family: `n = 4m`, `m ≥ 1`, with the weak weight condition `hwt` and the
arithmetic hypothesis `harith` (to be discharged by `EvenMargin.lean`). The leading term needs no
parity of `m`: `N_zero` and `padicValNat_centralBinom` hold for every `m`. -/
theorem permanent_ne_zero_even_lo (m : ℕ) (hm1 : 1 ≤ m)
    (hwt : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 → padicValNat 2 ((4 * m - 1).choose k) ≤ k + k % 2)
    (harith : ∀ (h g : Fin (2 * m) → ℕ) (lo : ℕ), 1 ≤ lo → (∀ i, h i ≠ 0 → lo ≤ h i) →
      (∀ i, g i ≠ 0 → lo ≤ g i) →
      ((∃ i, h i ≠ 0 ∧ lo = h i) ∨ (∃ i, g i ≠ 0 ∧ lo = g i)) →
      ((supp h).Nonempty ∨ (supp g).Nonempty) →
      ∀ j j' : ℕ, j ≤ (supp h).card → (supp h).card ≤ 2 * j → j' ≤ (supp g).card →
      (supp g).card ≤ 2 * j' → 1 ≤ j + j' → j ≤ m → j' ≤ m →
      2 * padicValNat 2 ((2 * m).factorial) + s2 m + 1 ≤
        (∑ i ∈ supp h, gK m (h i)) + (∑ i ∈ supp g, gK m (g i)) + j + j' +
        padicValNat 2 ((2 * m - (supp h).card).factorial) +
        padicValNat 2 ((2 * m - (supp g).card).factorial) +
        padicValNat 2 ((2 * m - j - j').choose (m - j)) +
        tauCL (2 * m) lo (∑ i, h i + ∑ i, g i)) :
    (OMA.S_oeis_a397445.krawtchouk (4 * m)).permanent ≠ 0 := by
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
    obtain ⟨u, hu⟩ := prod_Rn_gain_even m hwt (fun i => (h i).val)
    obtain ⟨v, hv⟩ := prod_Rn_gain_even m hwt (fun i => (g i).val)
    obtain ⟨lo, hlo1, hloh, hlog, hatt⟩ := exists_min_label (fun i => (h i).val) (fun i => (g i).val) hne
    obtain ⟨w, hw3⟩ := col_bound_even_lo m (fun i => (h i).val) (fun i => (g i).val) lo hlo1 hloh hlog hne
      (harith (fun i => (h i).val) (fun i => (g i).val) lo hlo1 hloh hlog hatt hne)
    refine ⟨u * v * w, ?_⟩
    have e1 : A h = 2 ^ (vC + ∑ i ∈ supp fun i => (h i).val, gK m ((h i).val)) * u := hu
    have e2 : A g = 2 ^ (vC + ∑ i ∈ supp fun i => (g i).val, gK m ((g i).val)) * v := hv
    simp only [hT]
    rw [e1, e2]
    have e3 := hw3
    calc (2 : ℤ) ^ (vC + ∑ i ∈ supp fun i => (h i).val, gK m ((h i).val)) * u *
          (2 ^ (vC + ∑ i ∈ supp fun i => (g i).val, gK m ((g i).val)) * v) *
          ∑ S ∈ F, N S (fun i => (h i).val) * N Sᶜ (fun i => (g i).val)
        = 2 ^ vC * 2 ^ vC * u * v * (2 ^ ((∑ i ∈ supp fun i => (h i).val, gK m ((h i).val)) +
            ∑ i ∈ supp fun i => (g i).val, gK m ((g i).val)) *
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
    have := lead_sum_ev m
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
      padicValNat_prod_eq_ev _ _ hCne, padicValNat_centralBinom, hV, hvC]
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



end KrawDev

/-!
# G. Settled lemmas for the general odd-`m` case (n ≡ 12, 20, 28 mod 32)

Paper outline: doc section Toward n ≡ 12, 20, 28 mod 32. These four facts are settled and
independent; the two remaining steps (e-free and e-surviving margin bounds) will use them.
-/

namespace KrawDev

open Finset

private lemma v2_two_mul (x : ℕ) (hx : x ≠ 0) : padicValNat 2 (2 * x) = 1 + padicValNat 2 x := by
  rw [padicValNat.mul (by norm_num) hx, padicValNat.self (by norm_num)]

private lemma descF_ne (n k : ℕ) (h : k ≤ n) : n.descFactorial k ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

/-- **G1** Even/odd split of the falling factorial `(2m)_p`: the even factors are `2(m - s)`,
`s < ⌈p/2⌉`. -/
theorem padicValNat_two_mul_descFactorial (m p : ℕ) (hp : p ≤ 2 * m) :
    padicValNat 2 ((2 * m).descFactorial p) =
      (p + 1) / 2 + padicValNat 2 (m.descFactorial ((p + 1) / 2)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have ih' := ih (by omega)
    rw [Nat.descFactorial_succ, padicValNat.mul (by omega) (descF_ne _ _ (by omega)), ih']
    rcases Nat.even_or_odd' p with ⟨s, rfl | rfl⟩
    · have e1 : (2 * s + 1) / 2 = s := by omega
      have e2 : (2 * s + 1 + 1) / 2 = s + 1 := by omega
      have e3 : 2 * m - 2 * s = 2 * (m - s) := by omega
      rw [e1, e2, e3, v2_two_mul _ (by omega), Nat.descFactorial_succ,
        padicValNat.mul (by omega) (descF_ne _ _ (by omega))]
      ring
    · have e1 : (2 * s + 1 + 1) / 2 = s + 1 := by omega
      have e2 : (2 * s + 1 + 1 + 1) / 2 = s + 1 := by omega
      rw [e1, e2, padicValNat.eq_zero_of_not_dvd (by omega)]
      ring

/-- **G2** Exact identity behind the subset count:
`C(2m - j - j', m - j) · (2m)_{j+j'} = C(2m, m) · (m)_j · (m)_{j'}`. -/
theorem choose_mul_descFactorial (m j j' : ℕ) (hj : j ≤ m) (hj' : j' ≤ m) :
    (2 * m - j - j').choose (m - j) * (2 * m).descFactorial (j + j') =
      (2 * m).choose m * m.descFactorial j * m.descFactorial j' := by
  have hA : (2 * m - j - j').choose (m - j) * (m - j).factorial * (m - j').factorial
      = (2 * m - (j + j')).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m - j - j') (k := m - j) (by omega)
    have e1 : 2 * m - j - j' - (m - j) = m - j' := by omega
    have e2 : 2 * m - (j + j') = 2 * m - j - j' := by omega
    rw [e1] at h
    rw [e2, h]
  have hB : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
    have e1 : 2 * m - m = m := by omega
    rwa [e1] at h
  have hC : (2 * m - (j + j')).factorial * (2 * m).descFactorial (j + j') = (2 * m).factorial :=
    Nat.factorial_mul_descFactorial (by omega)
  have hDj : (m - j).factorial * m.descFactorial j = m.factorial :=
    Nat.factorial_mul_descFactorial hj
  have hDj' : (m - j').factorial * m.descFactorial j' = m.factorial :=
    Nat.factorial_mul_descFactorial hj'
  have hpos : 0 < (m - j).factorial * (m - j').factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (2 * m - j - j').choose (m - j) * (2 * m).descFactorial (j + j') *
        ((m - j).factorial * (m - j').factorial)
      = ((2 * m - j - j').choose (m - j) * (m - j).factorial * (m - j').factorial) *
          (2 * m).descFactorial (j + j') := by ring
    _ = (2 * m).factorial := by rw [hA, hC]
    _ = (2 * m).choose m * m.factorial * m.factorial := hB.symm
    _ = (2 * m).choose m * ((m - j).factorial * m.descFactorial j) *
          ((m - j').factorial * m.descFactorial j') := by rw [hDj, hDj']
    _ = (2 * m).choose m * m.descFactorial j * m.descFactorial j' *
          ((m - j).factorial * (m - j').factorial) := by ring

/-- **G3** At most one large valuation in a window: two numbers `m - i`, `m - i'` divisible by
`2^t` have indices differing by a multiple of `2^t`. -/
theorem min_padicValNat_sub_le (m i i' : ℕ) (hii' : i < i') (hi' : i' < m) :
    min (padicValNat 2 (m - i)) (padicValNat 2 (m - i')) ≤ padicValNat 2 (i' - i) := by
  have h1 : 2 ^ min (padicValNat 2 (m - i)) (padicValNat 2 (m - i')) ∣ m - i :=
    (pow_dvd_pow 2 (min_le_left _ _)).trans pow_padicValNat_dvd
  have h2 : 2 ^ min (padicValNat 2 (m - i)) (padicValNat 2 (m - i')) ∣ m - i' :=
    (pow_dvd_pow 2 (min_le_right _ _)).trans pow_padicValNat_dvd
  have h3 : 2 ^ min (padicValNat 2 (m - i)) (padicValNat 2 (m - i')) ∣ i' - i := by
    have e : i' - i = (m - i) - (m - i') := by omega
    rw [e]
    exact Nat.dvd_sub h1 h2
  exact (padicValNat_dvd_iff_le (by omega)).1 h3

/-- **G4** Kummer bound linking the dominant valuation to the weight at label `4 i₀`:
if `2^(e+2) ∣ n - 4 i₀` (i.e. `2^e ∣ m - i₀`), then the carries of `4 i₀ + (n - 1 - 4 i₀)`
are at least `e - v₂ i₀`. -/
theorem kummer_label_bound (n i0 e : ℕ) (hi0 : 1 ≤ i0) (hlt : 4 * i0 < n)
    (hdvd : 2 ^ (e + 2) ∣ n - 4 * i0) :
    e ≤ padicValNat 2 ((n - 1).choose (4 * i0)) + padicValNat 2 i0 := by
  -- `k · C(n-1, k) = (n - k) · C(n-1, k-1)` with `k = 4 i₀`; the right side has valuation `≥ e + 2`.
  have hk : 4 * i0 = (4 * i0 - 1) + 1 := by omega
  have hid := Nat.choose_succ_right_eq (n - 1) (4 * i0 - 1)
  rw [← hk, show n - 1 - (4 * i0 - 1) = n - 4 * i0 by omega] at hid
  have hC : (n - 1).choose (4 * i0) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hC' : (n - 1).choose (4 * i0 - 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hN : n - 4 * i0 ≠ 0 := by omega
  have hv := congrArg (padicValNat 2) hid
  rw [padicValNat.mul hC (by omega), padicValNat.mul hC' hN] at hv
  have h4 : padicValNat 2 (4 * i0) = 2 + padicValNat 2 i0 := by
    rw [padicValNat.mul (by norm_num) (by omega),
      show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  have hNv : e + 2 ≤ padicValNat 2 (n - 4 * i0) := (padicValNat_dvd_iff_le hN).1 hdvd
  omega

end KrawDev

/-!
# GC. Coupled margin inequality (restated GP3)

After DI1–DI3 (Dominant.lean), on a window `[0, K)` with dominant odd index `i* = 2A+1` and
`e = v₂(m - i*) ≤ 4 i* - 2 = 8A + 2` (P3), the valuations are exactly
`a i = if i = i* then e else if i odd then min (v₂ |i - i*|) e else 0`.
`Fs A e k = ∑_{i<k} a i`. GC1 is the margin inequality for this explicit sequence.
Checked exhaustively in C for all windows `K ≤ 2000` (dev/kraw/scans/coupled.c): min slack 0
(i.e. `E = 1`) only at the trivial corner; `E ≥ 3` whenever the dominant index is inside.
-/

namespace KrawDev

open Finset

/-- distance on ℕ -/
def ndist (i k : ℕ) : ℕ := if i ≤ k then k - i else i - k

/-- The induced valuation sequence. -/
def aseq (A e i : ℕ) : ℕ :=
  if i = 2 * A + 1 then e else if i % 2 = 1 then min (padicValNat 2 (ndist i (2 * A + 1))) e else 0

/-- Partial sums. -/
def Fs (A e k : ℕ) : ℕ := ∑ i ∈ range k, aseq A e i

/-! ## GC1 as an exact model inequality

The sequence `aseq A e` has an explicit prefix sum (proved below, `Fs_eq_Fm`):
* below `i* = 2A+1`: `Fs k = Mlow A e (k/2)`, `Mlow A e x = ∑_{s<x} min (1 + v₂ (A - s)) e`
  (the odd index `2s+1` sits at distance `2(A-s)` from `i*`);
* above: `Fs k = Mlow A e A + e + Ghigh e (B k)`, `B k = (k - (2A+2)) / 2` (odd indices strictly
  between `i*` and `k`), `Ghigh e B = ∑_{t<B} min (1 + v₂ (t+1)) e`.
P3 is exactly `min (1 + v₂ (A - s)) e ≤ 8s + 2` for `s < A` together with `e ≤ 8A + 2` (above `i*`
every term is `≤ e < 4i - 2`). So GC1 is equivalent to `coupled_margin_model`, an inequality in
`Mlow`, `Ghigh`, `e` only, split into three cases by the coefficient of `e`.

Rule (from two false over-approximations): every block on the right (`Fm j - Fm w`,
`Fm j' - Fm r'`) must stay an exact model sum; a plain count fails
(`core_low`-type: `A = s0 + 2^(8 s0 + 1)`, `s0 = 11`, `p = j = 47`; `j'`-side:
`A = 257, e = 2058, p = 1031, j = 1027, j' = 4`), and replacing `Mlow A e A` by `Ψ A` fails at
`A = 128` (P3 below `i*` is essential). Only left-hand terms may be over-approximated.
Tight (equality-type) families of the `u > i*` case: `p = j = 2u - 1`, `j' = 0`, `e = 8A + 2`,
`u = i* + 1` (the block and the background cancel; the margin is `⌊3p/2⌋ + j - q - e`).
-/

/-- `∑_{s<x} min (1 + v₂ (A - s)) e`: valuations at the odd indices `2s+1 < 2x` below `i*`. -/
def Mlow (A e x : ℕ) : ℕ := ∑ s ∈ range x, min (1 + padicValNat 2 (A - s)) e

/-- `∑_{t<B} min (1 + v₂ (t+1)) e`: valuations at the first `B` odd indices above `i*`. -/
def Ghigh (e B : ℕ) : ℕ := ∑ t ∈ range B, min (1 + padicValNat 2 (t + 1)) e

/-- The explicit prefix sum of `aseq A e`. -/
def Fm (A e k : ℕ) : ℕ :=
  if k ≤ 2 * A + 1 then Mlow A e (k / 2) else Mlow A e A + e + Ghigh e ((k - (2 * A + 2)) / 2)

private lemma aseq_even (A e i : ℕ) (h : i % 2 = 0) : aseq A e i = 0 := by
  unfold aseq
  split_ifs <;> omega

private lemma Fs_succ (A e k : ℕ) : Fs A e (k + 1) = Fs A e k + aseq A e k := by
  unfold Fs; rw [sum_range_succ]

private lemma sum_range_odd (g : ℕ → ℕ) (hg : ∀ i, i % 2 = 0 → g i = 0) (u : ℕ) :
    ∑ i ∈ range u, g i = ∑ s ∈ range (u / 2), g (2 * s + 1) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one u with h | h
    · rw [hg u h, add_zero, show (u + 1) / 2 = u / 2 by omega]
    · rw [show (u + 1) / 2 = u / 2 + 1 by omega, sum_range_succ,
        show 2 * (u / 2) + 1 = u by omega]

theorem aseq_low (A e s : ℕ) (hs : s < A) :
    aseq A e (2 * s + 1) = min (1 + padicValNat 2 (A - s)) e := by
  unfold aseq
  rw [if_neg (by omega), if_pos (by omega)]
  have hd : ndist (2 * s + 1) (2 * A + 1) = 2 * (A - s) := by
    unfold ndist; rw [if_pos (by omega)]; omega
  rw [hd, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]

/-- Below `i*` exactly: `Fs u = ∑_{s < u/2} min (1 + v₂ (A - s)) e`. -/
private lemma Fs_low_exact (A e u : ℕ) (hu : u ≤ 2 * A + 1) :
    Fs A e u = ∑ s ∈ range (u / 2), min (1 + padicValNat 2 (A - s)) e := by
  unfold Fs
  rw [sum_range_odd (aseq A e) (fun i h => aseq_even A e i h) u]
  exact sum_congr rfl fun s hs => aseq_low A e s (by rw [mem_range] at hs; omega)

/-- Above `i*`: `Fs k = Fs (2A+1) + e + ∑_{t < B k} min (1 + v₂ (t+1)) e`. -/
private lemma Fs_high (A e k : ℕ) (hk : 2 * A + 2 ≤ k) :
    Fs A e k = Fs A e (2 * A + 1) + e +
      ∑ t ∈ range ((k - (2 * A + 2)) / 2), min (1 + padicValNat 2 (t + 1)) e := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : Fs A e (2 * A + 2) = Fs A e (2 * A + 1) + aseq A e (2 * A + 1) :=
      Fs_succ A e (2 * A + 1)
    have h2 : aseq A e (2 * A + 1) = e := by simp [aseq]
    rw [h1, h2, Nat.sub_self, Nat.zero_div, range_zero, sum_empty, add_zero]
  | succ k hk ih =>
    rw [Fs_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [aseq_even A e k h, show (k + 1 - (2 * A + 2)) / 2 = (k - (2 * A + 2)) / 2 by omega]
      ring
    · rw [show (k + 1 - (2 * A + 2)) / 2 = (k - (2 * A + 2)) / 2 + 1 by omega, sum_range_succ]
      have : aseq A e k = min (1 + padicValNat 2 ((k - (2 * A + 2)) / 2 + 1)) e := by
        unfold aseq
        rw [if_neg (by omega), if_pos h]
        have hd : ndist k (2 * A + 1) = 2 * ((k - (2 * A + 2)) / 2 + 1) := by
          unfold ndist; rw [if_neg (by omega)]; omega
        rw [hd, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
      rw [this]
      ring

/-- The prefix sums of `aseq` are the explicit model. -/
theorem Fs_eq_Fm (A e k : ℕ) : Fs A e k = Fm A e k := by
  unfold Fm Mlow Ghigh
  split_ifs with hk
  · exact Fs_low_exact A e k hk
  · rw [Fs_high A e k (by omega), Fs_low_exact A e (2 * A + 1) le_rfl,
      show (2 * A + 1) / 2 = A by omega]

/-! The original GC1 (`coupled_margin`, P3 only) was false (dev/kraw/scans/GC1_counterexample.md)
and has been removed with its three case cores; see `coupled_margin_cap` in CoupledFinal.lean. -/

end KrawDev

/-!
# DI. The dominant index

Tools for the coupled form of GM1: `F k = ∑_{i<k} v₂ (m - i)` (DI1), even indices contribute
nothing (DI2), every index is pinned by the dominant one `i*` (DI3:
`v₂ (m - i) = min (v₂ |i - i*|) e`, `e = v₂ (m - i*)`), and the closed form of the pinned sum over
odd indices (DI4).
-/

namespace KrawDev

open Finset

private lemma descF_ne_di (n k : ℕ) (h : k ≤ n) : n.descFactorial k ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

/-- **DI1** -/
theorem descFactorial_padicVal_sum (m k : ℕ) (hk : k ≤ m) :
    padicValNat 2 (m.descFactorial k) = ∑ i ∈ range k, padicValNat 2 (m - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, padicValNat.mul (by omega) (descF_ne_di _ _ (by omega)),
      ih (by omega), sum_range_succ]
    ring

/-- **DI2** -/
theorem padicVal_even_index (m i : ℕ) (hm : m % 2 = 1) (hi : i % 2 = 0) (him : i < m) :
    padicValNat 2 (m - i) = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

private lemma odd_part_di {a e : ℕ} (ha : a ≠ 0) (hv : padicValNat 2 a = e) :
    ∃ a', a = 2 ^ e * a' ∧ a' % 2 = 1 := by
  obtain ⟨a', ha'⟩ := (pow_padicValNat_dvd : 2 ^ padicValNat 2 a ∣ a)
  rw [hv] at ha'
  refine ⟨a', ha', ?_⟩
  by_contra hc
  have h2 : 2 ^ (e + 1) ∣ a := ⟨a' / 2, by rw [ha', pow_succ]; rw [mul_assoc]; congr 1; omega⟩
  have := (padicValNat_dvd_iff_le ha).1 h2
  omega

private lemma two_pow_succ_dvd_add_di {a b e : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hva : padicValNat 2 a = e) (hvb : padicValNat 2 b = e) : 2 ^ (e + 1) ∣ a + b := by
  obtain ⟨a', rfl, ha'⟩ := odd_part_di ha hva
  obtain ⟨b', rfl, hb'⟩ := odd_part_di hb hvb
  exact ⟨(a' + b') / 2, by rw [pow_succ, ← mul_add, mul_assoc]; congr 1; omega⟩

/-- **DI3** The dominant index pins every other one: with `e = v₂ (m - i*)` maximal and
`d = |i - i*|`, `v₂ (m - i) = min (v₂ d) e`, and `v₂ d ≠ e`. -/
theorem dominant_exact (m i is : ℕ) (hi : i < m) (his : is < m) (hne : i ≠ is)
    (hle : padicValNat 2 (m - i) ≤ padicValNat 2 (m - is)) :
    padicValNat 2 (m - i) =
        min (padicValNat 2 (if i ≤ is then is - i else i - is)) (padicValNat 2 (m - is)) ∧
      padicValNat 2 (if i ≤ is then is - i else i - is) ≠ padicValNat 2 (m - is) := by
  set d := if i ≤ is then is - i else i - is with hd
  set e := padicValNat 2 (m - is) with he
  set δ := padicValNat 2 d with hδ
  have hd0 : d ≠ 0 := by rw [hd]; split_ifs <;> omega
  have hx0 : m - i ≠ 0 := by omega
  have hy0 : m - is ≠ 0 := by omega
  -- the two configurations: `m - i = (m - is) + d` or `m - is = (m - i) + d`
  have hrel : (i < is ∧ m - i = (m - is) + d) ∨ (is < i ∧ m - is = (m - i) + d) := by
    rw [hd]; split_ifs <;> omega
  have hy : ∀ k, k ≤ e → 2 ^ k ∣ m - is := fun k hk => (pow_dvd_pow 2 hk).trans pow_padicValNat_dvd
  have hdd : ∀ k, k ≤ δ → 2 ^ k ∣ d := fun k hk => (pow_dvd_pow 2 hk).trans pow_padicValNat_dvd
  -- common divisors pass to `m - i`
  have hx : ∀ k, k ≤ e → k ≤ δ → 2 ^ k ∣ m - i := by
    intro k hke hkd
    rcases hrel with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h]; exact dvd_add (hy k hke) (hdd k hkd)
    · have : m - i = (m - is) - d := by omega
      rw [this]; exact Nat.dvd_sub (hy k hke) (hdd k hkd)
  have hlow : min δ e ≤ padicValNat 2 (m - i) :=
    (padicValNat_dvd_iff_le hx0).1 (hx _ (min_le_right _ _) (min_le_left _ _))
  have hne' : δ ≠ e := by
    intro hde
    have hxe : padicValNat 2 (m - i) = e := by
      apply le_antisymm hle; have := hlow; rw [hde, min_self] at this; exact this
    rcases hrel with ⟨_, h⟩ | ⟨_, h⟩
    · have h2 := two_pow_succ_dvd_add_di hy0 hd0 rfl hde
      rw [← h] at h2
      have := (padicValNat_dvd_iff_le hx0).1 h2
      omega
    · have h2 := two_pow_succ_dvd_add_di hx0 hd0 hxe hde
      rw [← h] at h2
      have := (padicValNat_dvd_iff_le hy0).1 h2
      omega
  refine ⟨?_, hne'⟩
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · -- `δ < e`: exactly `δ`
    rw [min_eq_left hlt.le]
    apply le_antisymm _ (by have := hlow; rwa [min_eq_left hlt.le] at this)
    by_contra hc
    push_neg at hc
    have hx1 : 2 ^ (δ + 1) ∣ m - i := (pow_dvd_pow 2 hc).trans pow_padicValNat_dvd
    have hy1 := hy (δ + 1) hlt
    have hd1 : 2 ^ (δ + 1) ∣ d := by
      rcases hrel with ⟨_, h⟩ | ⟨_, h⟩
      · have : d = (m - i) - (m - is) := by omega
        rw [this]; exact Nat.dvd_sub hx1 hy1
      · have : d = (m - is) - (m - i) := by omega
        rw [this]; exact Nat.dvd_sub hy1 hx1
    have := (padicValNat_dvd_iff_le hd0).1 hd1
    omega
  · -- `δ > e`: exactly `e`
    rw [min_eq_right hgt.le]
    apply le_antisymm hle
    have := hlow; rwa [min_eq_right hgt.le] at this

private lemma v2_two_mul_di (x : ℕ) (hx : x ≠ 0) : padicValNat 2 (2 * x) = 1 + padicValNat 2 x := by
  rw [padicValNat.mul (by norm_num) hx, padicValNat.self (by norm_num)]

private lemma sum_v_succ_di (n : ℕ) :
    ∑ j ∈ range n, padicValNat 2 (j + 1) = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    ring

/-- `∑_{s < N} v₂ |s - A| = v₂ (A!) + v₂ ((N-1-A)!)` for `A < N`. -/
private lemma sum_dist_di (A N : ℕ) (hA : A < N) :
    ∑ s ∈ range N, (if s < A then padicValNat 2 (A - s) else padicValNat 2 (s - A)) =
      padicValNat 2 A.factorial + padicValNat 2 (N - 1 - A).factorial := by
  rw [← sum_range_add_sum_Ico _ (show A ≤ N by omega)]
  congr 1
  · rw [← sum_v_succ_di A, ← sum_range_reflect (fun j => padicValNat 2 (j + 1)) A]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    simp only [if_pos hj]
    congr 1
    omega
  · rw [sum_Ico_eq_sum_range, show N - A = (N - 1 - A) + 1 by omega, sum_range_succ']
    simp only [show ∀ k, ¬ (A + k < A) by omega, if_false, Nat.add_sub_cancel_left,
      lt_self_iff_false, Nat.sub_self, padicValNat_zero_right, add_zero]
    exact sum_v_succ_di _

/-- **DI4** Closed form of the pinned sum over odd indices around `i* = 2A + 1`, `B` odd indices
above it: distances are `2t`, `t = 1..A` and `t = 1..B`, each below `2^e`. -/
theorem sum_min_v2_closed (A B e : ℕ) (he : 2 * (A + B) < 2 ^ e) :
    ∑ i ∈ (range (2 * A + 2 * B + 2)).filter (fun i => i % 2 = 1 ∧ i ≠ 2 * A + 1),
        min (padicValNat 2 (if i ≤ 2 * A + 1 then 2 * A + 1 - i else i - (2 * A + 1))) e =
      A + padicValNat 2 A.factorial + B + padicValNat 2 B.factorial := by
  set N := A + B + 1 with hN
  -- reindex the odd `i = 2s + 1`, `s < N`, `s ≠ A`
  have hset : (range (2 * A + 2 * B + 2)).filter (fun i => i % 2 = 1 ∧ i ≠ 2 * A + 1) =
      ((range N).erase A).image (fun s => 2 * s + 1) := by
    ext i
    simp only [mem_filter, mem_range, mem_image, mem_erase]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨i / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨s, ⟨hsA, hs⟩, rfl⟩
      omega
  rw [hset, sum_image (by intro a _ b _ h; simp only at h; omega)]
  -- each term is `1 + v₂ |s - A|`
  have hterm : ∀ s ∈ (range N).erase A,
      min (padicValNat 2 (if 2 * s + 1 ≤ 2 * A + 1 then 2 * A + 1 - (2 * s + 1)
        else 2 * s + 1 - (2 * A + 1))) e =
      1 + (if s < A then padicValNat 2 (A - s) else padicValNat 2 (s - A)) := by
    intro s hs
    rw [mem_erase, mem_range] at hs
    set t := if s < A then A - s else s - A with ht
    have ht0 : t ≠ 0 := by rw [ht]; split_ifs <;> omega
    have htle : t ≤ A + B := by rw [ht]; split_ifs <;> omega
    have hdist : (if 2 * s + 1 ≤ 2 * A + 1 then 2 * A + 1 - (2 * s + 1)
        else 2 * s + 1 - (2 * A + 1)) = 2 * t := by
      rw [ht]; split_ifs <;> omega
    have hvt : (if s < A then padicValNat 2 (A - s) else padicValNat 2 (s - A)) =
        padicValNat 2 t := by rw [ht]; split_ifs <;> rfl
    rw [hdist, hvt, v2_two_mul_di t ht0]
    apply min_eq_left
    -- `2^(v₂ (2t)) ≤ 2t ≤ 2(A+B) < 2^e`
    have hle : 2 ^ padicValNat 2 (2 * t) ≤ 2 * t :=
      Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hlt : 2 ^ padicValNat 2 (2 * t) < 2 ^ e := by omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hlt
    rw [v2_two_mul_di t ht0] at this
    omega
  rw [sum_congr rfl hterm, sum_add_distrib, sum_const, card_erase_of_mem (mem_range.2 (by omega)),
    card_range, smul_eq_mul, mul_one]
  -- the `s = A` term of the distance sum is `v₂ 0 = 0`
  have hzero : ∑ s ∈ (range N).erase A,
      (if s < A then padicValNat 2 (A - s) else padicValNat 2 (s - A)) =
      ∑ s ∈ range N, (if s < A then padicValNat 2 (A - s) else padicValNat 2 (s - A)) := by
    rw [← add_sum_erase (range N) _ (mem_range.2 (show A < N by omega))]
    simp
  rw [hzero, sum_dist_di A N (by omega), show N - 1 - A = B by omega]
  omega

end KrawDev

/-!
# CL. Toward `core_low` (the case `u ≤ i*` of GC1)

Notation: `o = ⌊u/2⌋`, `w' = ⌊w/2⌋`, `j'' = ⌊j/2⌋`, `m_s = min (1 + v₂ (A - s)) e`, and the capped
Legendre sum `Ψc_K x = ∑_{t=1}^{x} min (1 + v₂ t) K` (`Psic K x`).
* **CL1** `Ψc_K x = x + ∑_{1 ≤ k < K} ⌊x / 2^k⌋` (`K ≥ 1`); hence `Ψc_K` is superadditive and monotone.
* **CL2** Inside `Mlow A e o`, let `s0 < o` maximise `v₂ (A - s)`, `V = v₂ (A - s0)`,
  `K = min (V+1) e`. Then `Mlow A e o = m_{s0} + Ψc_K s0 + Ψc_K (o-1-s0)` (DI3), and for
  `s0 < a ≤ b ≤ A`, `∑_{a ≤ s < b} m_s ≥ Ψc_K (b - a)`.
* **CL3** `core_low` when `D = j'' - w' ≥ o - 1` and `j ≤ i*`: the block beats the background
  (`Ψc_K D ≥ Ψc_K (o-1)`) and the spike `m_{s0} ≤ 8 s0 + 2 ≤ 8o - 6` is paid by
  `⌊3p/2⌋ + j - q - 1 ≥ (3u - 2) + (2o - 3) - 1 ≥ 8o - 6`.
-/

namespace KrawDev

open Finset

/-- Capped Legendre sum `Ψc_K x = ∑_{t=1}^{x} min (1 + v₂ t) K`. -/
def Psic (K x : ℕ) : ℕ := ∑ t ∈ range x, min (1 + padicValNat 2 (t + 1)) K

private lemma min_cap_eq (K n : ℕ) (hK : 1 ≤ K) (hn : n ≠ 0) :
    min (1 + padicValNat 2 n) K = 1 + ∑ k ∈ Ico 1 K, (if 2 ^ k ∣ n then 1 else 0) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [sum_Ico_succ_top hK, ← add_assoc, ← ih]
    by_cases h : 2 ^ K ∣ n
    · have := (padicValNat_dvd_iff_le hn).1 h
      rw [if_pos h, min_eq_right (by omega), min_eq_right (by omega)]
    · have : ¬ K ≤ padicValNat 2 n := fun hle => h ((padicValNat_dvd_iff_le hn).2 hle)
      rw [if_neg h, min_eq_left (by omega), min_eq_left (by omega), add_zero]

/-- **CL1** Capped Legendre formula. -/
theorem psic_formula (K x : ℕ) (hK : 1 ≤ K) :
    Psic K x = x + ∑ k ∈ Ico 1 K, x / 2 ^ k := by
  induction x with
  | zero => simp [Psic]
  | succ x ih =>
    unfold Psic at ih ⊢
    rw [sum_range_succ, ih, min_cap_eq K (x + 1) hK (by omega)]
    have : ∑ k ∈ Ico 1 K, (x + 1) / 2 ^ k =
        ∑ k ∈ Ico 1 K, (x / 2 ^ k + if 2 ^ k ∣ x + 1 then 1 else 0) :=
      sum_congr rfl fun k _ => Nat.succ_div
    rw [this, sum_add_distrib]
    ring

/-- **CL1** Superadditivity. -/
theorem psic_superadd (K a b : ℕ) (hK : 1 ≤ K) : Psic K a + Psic K b ≤ Psic K (a + b) := by
  rw [psic_formula K a hK, psic_formula K b hK, psic_formula K (a + b) hK]
  have := sum_le_sum (s := Ico 1 K) fun k _ => Nat.div_add_div_le_add_div (x := a) (y := b) (z := 2 ^ k)
  rw [sum_add_distrib] at this
  omega

/-- **CL1** Monotonicity. -/
theorem psic_mono (K a b : ℕ) (hab : a ≤ b) : Psic K a ≤ Psic K b :=
  sum_le_sum_of_subset (range_mono hab)

/-- The full background below `i*` is a capped Legendre sum: `Mlow A e A = Ψc_e A`
(reindex `t = A - s`). -/
theorem mlow_full_eq_psic (A e : ℕ) : Mlow A e A = Psic e A := by
  unfold Mlow Psic
  rw [← sum_range_reflect (fun t => min (1 + padicValNat 2 (t + 1)) e) A]
  apply sum_congr rfl
  intro s hs
  rw [mem_range] at hs
  show min (1 + padicValNat 2 (A - s)) e = min (1 + padicValNat 2 (A - 1 - s + 1)) e
  rw [show A - 1 - s + 1 = A - s by omega]

/-- `Ghigh e B = Ψc_e B` (by definition). -/
theorem ghigh_eq_psic (e B : ℕ) : Ghigh e B = Psic e B := rfl

private lemma min_shuffle (a V e : ℕ) : min (1 + min a V) e = min (1 + a) (min (V + 1) e) := by
  simp only [min_def]
  split_ifs <;> omega

private lemma min_le_aux (x V y e : ℕ) (h : min x V ≤ y) :
    min (1 + x) (min (V + 1) e) ≤ min (1 + y) e := by
  simp only [min_def] at *
  split_ifs at * <;> omega

/-- **CL2** (upper, in fact exact) The local dominant `s0` of `[0, o)` pins every other term. -/
theorem mlow_upper (A e o s0 : ℕ) (ho : o ≤ A) (hs0 : s0 < o)
    (hmax : ∀ s, s < o → padicValNat 2 (A - s) ≤ padicValNat 2 (A - s0)) :
    Mlow A e o = min (1 + padicValNat 2 (A - s0)) e +
      Psic (min (padicValNat 2 (A - s0) + 1) e) s0 +
      Psic (min (padicValNat 2 (A - s0) + 1) e) (o - 1 - s0) := by
  have hterm : ∀ s, s < o → s ≠ s0 →
      min (1 + padicValNat 2 (A - s)) e =
        min (1 + padicValNat 2 (if s ≤ s0 then s0 - s else s - s0))
          (min (padicValNat 2 (A - s0) + 1) e) := by
    intro s hs hne
    rw [(dominant_exact A s s0 (by omega) (by omega) hne (hmax s hs)).1]
    exact min_shuffle _ _ _
  unfold Mlow
  rw [← sum_range_add_sum_Ico _ (show s0 + 1 ≤ o by omega), sum_range_succ]
  have hlow : ∑ s ∈ range s0, min (1 + padicValNat 2 (A - s)) e =
      Psic (min (padicValNat 2 (A - s0) + 1) e) s0 := by
    unfold Psic
    rw [← sum_range_reflect
      (fun t => min (1 + padicValNat 2 (t + 1)) (min (padicValNat 2 (A - s0) + 1) e)) s0]
    apply sum_congr rfl
    intro s hs
    rw [mem_range] at hs
    show min (1 + padicValNat 2 (A - s)) e =
      min (1 + padicValNat 2 (s0 - 1 - s + 1)) (min (padicValNat 2 (A - s0) + 1) e)
    rw [hterm s (by omega) (by omega), if_pos (by omega), show s0 - 1 - s + 1 = s0 - s by omega]
  have hhigh : ∑ s ∈ Ico (s0 + 1) o, min (1 + padicValNat 2 (A - s)) e =
      Psic (min (padicValNat 2 (A - s0) + 1) e) (o - 1 - s0) := by
    unfold Psic
    rw [sum_Ico_eq_sum_range, show o - (s0 + 1) = o - 1 - s0 by omega]
    apply sum_congr rfl
    intro t ht
    rw [mem_range] at ht
    show min (1 + padicValNat 2 (A - (s0 + 1 + t))) e =
      min (1 + padicValNat 2 (t + 1)) (min (padicValNat 2 (A - s0) + 1) e)
    rw [hterm (s0 + 1 + t) (by omega) (by omega), if_neg (by omega),
      show s0 + 1 + t - s0 = t + 1 by omega]
  rw [hlow, hhigh]
  ring

/-- **CL2** (lower) A block above the local dominant carries at least `Ψc_K` of its length. -/
theorem mlow_block_lower (A e s0 a b : ℕ) (he1 : 1 ≤ e) (hsa : s0 < a) (hab : a ≤ b)
    (hbA : b ≤ A) :
    Psic (min (padicValNat 2 (A - s0) + 1) e) (b - a) ≤
      ∑ s ∈ Ico a b, min (1 + padicValNat 2 (A - s)) e := by
  set K := min (padicValNat 2 (A - s0) + 1) e with hK
  have hK1 : 1 ≤ K := le_min (by omega) he1
  have hterm : ∀ s, a ≤ s → s < b → min (1 + padicValNat 2 (s - s0)) K ≤
      min (1 + padicValNat 2 (A - s)) e := by
    intro s h1 h2
    have h3 : 2 ^ min (padicValNat 2 (s - s0)) (padicValNat 2 (A - s0)) ∣ A - s0 :=
      (pow_dvd_pow 2 (min_le_right _ _)).trans pow_padicValNat_dvd
    have h4 : 2 ^ min (padicValNat 2 (s - s0)) (padicValNat 2 (A - s0)) ∣ s - s0 :=
      (pow_dvd_pow 2 (min_le_left _ _)).trans pow_padicValNat_dvd
    have hd : 2 ^ min (padicValNat 2 (s - s0)) (padicValNat 2 (A - s0)) ∣ A - s := by
      rw [show A - s = (A - s0) - (s - s0) by omega]
      exact Nat.dvd_sub h3 h4
    have hle := (padicValNat_dvd_iff_le (by omega)).1 hd
    rw [hK]
    exact min_le_aux _ _ _ _ hle
  have hsplit : Psic K (a - s0 - 1 + (b - a)) = Psic K (a - s0 - 1) +
      ∑ t ∈ range (b - a), min (1 + padicValNat 2 (a - s0 - 1 + t + 1)) K := by
    unfold Psic
    rw [sum_range_add]
  have hsum : ∑ t ∈ range (b - a), min (1 + padicValNat 2 (a - s0 - 1 + t + 1)) K ≤
      ∑ s ∈ Ico a b, min (1 + padicValNat 2 (A - s)) e := by
    rw [sum_Ico_eq_sum_range]
    apply sum_le_sum
    intro t ht
    rw [mem_range] at ht
    rw [show a - s0 - 1 + t + 1 = a + t - s0 by omega]
    exact hterm (a + t) (by omega) (by omega)
  have hsup := psic_superadd K (a - s0 - 1) (b - a) hK1
  omega

private lemma Fm_low (A e k : ℕ) (hk : k ≤ 2 * A + 1) : Fm A e k = Mlow A e (k / 2) := by
  unfold Fm
  rw [if_pos hk]

private lemma Mlow_mono (A e x y : ℕ) (h : x ≤ y) : Mlow A e x ≤ Mlow A e y :=
  sum_le_sum_of_subset (range_mono h)

/-- **CL3** `core_low` when the block is at least as long as the background
(`D = ⌊j/2⌋ - ⌊w/2⌋ ≥ o - 1`) and `j ≤ i*`. -/
theorem core_low_bigD (A e p j p' j' : ℕ) (he1 : 1 ≤ e)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hne : 0 < p + p') (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1)
    (hjA : j ≤ 2 * A + 1)
    (hD : min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 ≤
      j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hqj : (j + j' + 1) / 2 ≤ j := by omega
  have hrj : (p + 1) / 2 ≤ j := by omega
  rw [Fm_low A e _ (by omega), Fm_low A e ((p + 1) / 2) (by omega),
    Fm_low A e ((p' + 1) / 2) (by omega), Fm_low A e j hjA, Fm_low A e j' (by omega)]
  have hmm : Mlow A e ((j + j' + 1) / 2 / 2) + Mlow A e ((p + 1) / 2 / 2) =
      Mlow A e (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2) +
        Mlow A e (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) := by
    rcases le_total ((p + 1) / 2) ((j + j' + 1) / 2) with h | h
    · rw [min_eq_left h, max_eq_right h, add_comm]
    · rw [min_eq_right h, max_eq_left h]
  have hwj : max ((p + 1) / 2) ((j + j' + 1) / 2) ≤ j := max_le hrj hqj
  have hur := min_le_left ((p + 1) / 2) ((j + j' + 1) / 2)
  have huq := min_le_right ((p + 1) / 2) ((j + j' + 1) / 2)
  have hqw := le_max_right ((p + 1) / 2) ((j + j' + 1) / 2)
  have hrw := le_max_left ((p + 1) / 2) ((j + j' + 1) / 2)
  have huw := min_le_max (a := (p + 1) / 2) (b := (j + j' + 1) / 2)
  have hr'j' := Mlow_mono A e ((p' + 1) / 2 / 2) (j' / 2) (by omega)
  have hblock : Mlow A e (j / 2) = Mlow A e (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) +
      ∑ s ∈ Ico (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) (j / 2),
        min (1 + padicValNat 2 (A - s)) e := by
    unfold Mlow
    rw [sum_range_add_sum_Ico _ (by omega)]
  generalize min ((p + 1) / 2) ((j + j' + 1) / 2) = u at *
  generalize max ((p + 1) / 2) ((j + j' + 1) / 2) = w at *
  by_cases ho : u / 2 = 0
  · have h0 : Mlow A e (u / 2) = 0 := by rw [ho]; simp [Mlow]
    omega
  · have hne' : (range (u / 2)).Nonempty := ⟨0, mem_range.2 (by omega)⟩
    obtain ⟨s0, hs0, hmax⟩ :=
      exists_max_image (range (u / 2)) (fun s => padicValNat 2 (A - s)) hne'
    rw [mem_range] at hs0
    have hup := mlow_upper A e (u / 2) s0 (by omega) hs0 (fun s hs => hmax s (mem_range.2 hs))
    have hsup := psic_superadd (min (padicValNat 2 (A - s0) + 1) e) s0 (u / 2 - 1 - s0)
      (le_min (by omega) he1)
    rw [show s0 + (u / 2 - 1 - s0) = u / 2 - 1 by omega] at hsup
    have hlowb := mlow_block_lower A e s0 (w / 2) (j / 2) he1 (by omega) (by omega) (by omega)
    have hmono := psic_mono (min (padicValNat 2 (A - s0) + 1) e) (u / 2 - 1) (j / 2 - w / 2) hD
    have hm0 := hP3low s0 (by omega)
    omega

/-- Valuations relative to any index `s0`: `m_s ≥ min (1 + v₂ |s - s0|) K`, `K = min (v₂ (A - s0) + 1) e`
(no maximality needed: `2^min` divides both `A - s0` and `|s - s0|`). -/
theorem m_ge_dist (A e s s0 : ℕ) (hs : s < A) (hs0 : s0 < A) (hne : s ≠ s0) :
    min (1 + padicValNat 2 (ndist s s0)) (min (padicValNat 2 (A - s0) + 1) e) ≤
      min (1 + padicValNat 2 (A - s)) e := by
  have h3 : 2 ^ min (padicValNat 2 (ndist s s0)) (padicValNat 2 (A - s0)) ∣ A - s0 :=
    (pow_dvd_pow 2 (min_le_right _ _)).trans pow_padicValNat_dvd
  have h4 : 2 ^ min (padicValNat 2 (ndist s s0)) (padicValNat 2 (A - s0)) ∣ ndist s s0 :=
    (pow_dvd_pow 2 (min_le_left _ _)).trans pow_padicValNat_dvd
  have hd : 2 ^ min (padicValNat 2 (ndist s s0)) (padicValNat 2 (A - s0)) ∣ A - s := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hn : ndist s s0 = s0 - s := by unfold ndist; rw [if_pos (by omega)]
      rw [hn] at h3 h4 ⊢
      rw [show A - s = (A - s0) + (s0 - s) by omega]; exact dvd_add h3 h4
    · have hn : ndist s s0 = s - s0 := by unfold ndist; rw [if_neg (by omega)]
      rw [hn] at h3 h4 ⊢
      rw [show A - s = (A - s0) - (s - s0) by omega]; exact Nat.dvd_sub h3 h4
  exact min_le_aux _ _ _ _ ((padicValNat_dvd_iff_le (by omega)).1 hd)

/-- The block above `s0` in exact Legendre form: `Ψc_K (b-1-s0) ≤ Ψc_K (a-1-s0) + ∑_{a ≤ s < b} m_s`. -/
theorem block_lower_exact (A e s0 a b : ℕ) (hsa : s0 < a) (hab : a ≤ b) (hbA : b ≤ A) :
    Psic (min (padicValNat 2 (A - s0) + 1) e) (b - 1 - s0) ≤
      Psic (min (padicValNat 2 (A - s0) + 1) e) (a - 1 - s0) +
        ∑ s ∈ Ico a b, min (1 + padicValNat 2 (A - s)) e := by
  set K := min (padicValNat 2 (A - s0) + 1) e with hK
  have hsplit : Psic K (a - s0 - 1 + (b - a)) = Psic K (a - s0 - 1) +
      ∑ t ∈ range (b - a), min (1 + padicValNat 2 (a - s0 - 1 + t + 1)) K := by
    unfold Psic
    rw [sum_range_add]
  have hsum : ∑ t ∈ range (b - a), min (1 + padicValNat 2 (a - s0 - 1 + t + 1)) K ≤
      ∑ s ∈ Ico a b, min (1 + padicValNat 2 (A - s)) e := by
    rw [sum_Ico_eq_sum_range]
    apply sum_le_sum
    intro t ht
    rw [mem_range] at ht
    have h := m_ge_dist A e (a + t) s0 (by omega) (by omega) (by omega)
    unfold ndist at h
    rw [if_neg (by omega)] at h
    rw [show a - s0 - 1 + t + 1 = a + t - s0 by omega]
    exact h
  rw [show a - s0 - 1 + (b - a) = b - 1 - s0 by omega, show a - s0 - 1 = a - 1 - s0 by omega]
    at hsplit
  rw [show a - s0 - 1 = a - 1 - s0 by omega] at hsum
  omega

private lemma sum_v_succ_cl (n : ℕ) :
    ∑ t ∈ range n, padicValNat 2 (t + 1) = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    ring

private lemma psic_le_two_cl (K x : ℕ) : Psic K x ≤ 2 * x := by
  have h1 : Psic K x ≤ ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) :=
    sum_le_sum fun _ _ => min_le_left _ _
  have h2 : ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) = x + padicValNat 2 x.factorial := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, sum_v_succ_cl]
  have h3 := padicValNat_two_factorial x
  omega

/-- **CL4 (pure core, `D < o - 1`)**: everything relative to the local dominant `s0` of `[0, o)`,
with `K = m_{s0} = min (1 + v₂ (A - s0)) e`. Checked in C (`dev/kraw/scans`): full search `j ≤ 200`
(all `s0 < o`, `K ≤ 8 s0 + 2`), targeted `j` near `1024, 2048, 4096, 8192` (`s0 ≥ o - 3`,
`K ≥ 8 s0 - 6`, `j' ≤ 12`): min slack `2` (e.g. `p = 2055, j = 2048, p' = j' = 7, s0 = 513,
K = 4106`). Both the P3 constraint below `s0` and the exact `j'`-side are needed: without them it
fails at `s0 = 32, K = 258` and at `s0 = 257, K = 2058, j' = 4`. **It is false with only `K ≤ 8 s0 + 2`** (local dominant at the P3 cap plus a
secondary spike: `s0 = 2 + 2^17`, `K = 8 s0 + 2` gives `-3`); under the cap `K ≤ 6 s0 + 4` the slack
is `≥ 2 s0 - 2` (`dev/kraw/scans/cl4_big.py`). -/
theorem core_low_smallD_pure (K s0 p j p' j' : ℕ) (hK1 : 1 ≤ K) (hK : K ≤ 8 * s0 + 2)
    (hKc : K ≤ 6 * s0 + 4)
    (hP3s : ∀ s, s < s0 → min (1 + padicValNat 2 (s0 - s)) K ≤ 8 * s + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hs0 : s0 < min ((p + 1) / 2) ((j + j' + 1) / 2) / 2)
    (hD : j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 <
      min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1) :
    (j + j' + 1) / 2 + 1 + K + Psic K s0 +
        Psic K (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) +
        Psic K (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) ≤
      3 * p / 2 + j + (3 * p' / 2 + j') + Psic K (j / 2 - 1 - s0) +
        ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2),
          (if s = s0 then K else min (1 + padicValNat 2 (ndist s s0)) K) := by
  -- With `K ≤ 6 s0 + 4` crude bounds suffice: `Ψc ≤ 2x`, the block term dominates the `w'`-term
  -- (`w ≤ j`), and `j + j' ≥ 2q - 1 ≥ 4o - 1`, `p ≥ j`.
  have hqj : (j + j' + 1) / 2 ≤ j := by omega
  have hrj : (p + 1) / 2 ≤ j := by omega
  have hwj : max ((p + 1) / 2) ((j + j' + 1) / 2) ≤ j := max_le hrj hqj
  have hur := min_le_left ((p + 1) / 2) ((j + j' + 1) / 2)
  have huq := min_le_right ((p + 1) / 2) ((j + j' + 1) / 2)
  have hA := psic_le_two_cl K s0
  have hB := psic_le_two_cl K (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0)
  have hmono := psic_mono K (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0)
    (j / 2 - 1 - s0) (by omega)
  generalize min ((p + 1) / 2) ((j + j' + 1) / 2) = u at *
  generalize max ((p + 1) / 2) ((j + j' + 1) / 2) = w at *
  omega

/-- **CL4s** (`s0 ≤ 2`, no cap): CL4 when the local dominant is one of the first three odd indices
(`i = 1, 3, 5`), with only `K ≤ 8 s0 + 2`. Needed for `hcap7` (Cap only for `i ≥ 7`). Mac measured min
slack 4 (`j < 700`). -/
theorem core_low_smallD_pure_s2 (K s0 p j p' j' : ℕ) (hK1 : 1 ≤ K) (hK : K ≤ 8 * s0 + 2)
    (hs2 : s0 ≤ 2)
    (hP3s : ∀ s, s < s0 → min (1 + padicValNat 2 (s0 - s)) K ≤ 8 * s + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hs0 : s0 < min ((p + 1) / 2) ((j + j' + 1) / 2) / 2)
    (hD : j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 <
      min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1) :
    (j + j' + 1) / 2 + 1 + K + Psic K s0 +
        Psic K (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) +
        Psic K (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) ≤
      3 * p / 2 + j + (3 * p' / 2 + j') + Psic K (j / 2 - 1 - s0) +
        ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2),
          (if s = s0 then K else min (1 + padicValNat 2 (ndist s s0)) K) := by
  by_cases h6 : K ≤ 6 * s0 + 4
  · exact core_low_smallD_pure K s0 p j p' j' hK1 hK h6 hP3s hj hp hj' hp' hjj hs0 hD
  · -- only `s0 = 2`, `K ∈ {17, 18}` is left
    have hs : s0 = 2 := by omega
    subst hs
    have hqj : (j + j' + 1) / 2 ≤ j := by omega
    have hrj : (p + 1) / 2 ≤ j := by omega
    have hwj : max ((p + 1) / 2) ((j + j' + 1) / 2) ≤ j := max_le hrj hqj
    have hur := min_le_left ((p + 1) / 2) ((j + j' + 1) / 2)
    have huq := min_le_right ((p + 1) / 2) ((j + j' + 1) / 2)
    have hqw := le_max_right ((p + 1) / 2) ((j + j' + 1) / 2)
    have hrw := le_max_left ((p + 1) / 2) ((j + j' + 1) / 2)
    have huw := min_le_max (a := (p + 1) / 2) (b := (j + j' + 1) / 2)
    -- `Ψc_K 2 = min 1 K + min 2 K ≤ 3`
    have hA : Psic K 2 ≤ 3 := by
      have h1 : padicValNat 2 1 = 0 := padicValNat_one_right 2
      have h2 : padicValNat 2 2 = 1 := padicValNat.self (by norm_num)
      unfold Psic
      rw [sum_range_succ, sum_range_one]
      simp only [zero_add, show (1 : ℕ) + 1 = 2 by rfl, h1, h2]
      have := min_le_left (1 + 0) K
      have := min_le_left (1 + 1) K
      omega
    have hB := psic_le_two_cl K (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - 2)
    -- the block: `Ψc (j''-3) ≥ Ψc (w'-3) + (j'' - w')`
    have hsup := psic_superadd K (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - 2)
      (j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) hK1
    rw [show max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - 2 +
        (j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) = j / 2 - 1 - 2 by omega] at hsup
    have hDx : j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 ≤
        Psic K (j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) := by
      rw [psic_formula K _ hK1]
      omega
    rcases le_total ((p + 1) / 2) ((j + j' + 1) / 2) with h | h
    · rw [min_eq_left h, max_eq_right h] at *
      generalize hR : (p + 1) / 2 = R at *
      generalize hQ : (j + j' + 1) / 2 = Q at *
      omega
    · rw [min_eq_right h, max_eq_left h] at *
      generalize hR : (p + 1) / 2 = R at *
      generalize hQ : (j + j' + 1) / 2 = Q at *
      omega

/-- `core_low` when `j ≤ i*` and `D < o - 1`, from CL4. -/
theorem core_low_smallD (A e p j p' j' : ℕ) (he1 : 1 ≤ e)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 4)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hjA : j ≤ 2 * A + 1)
    (hD : j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 <
      min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hqj : (j + j' + 1) / 2 ≤ j := by omega
  have hrj : (p + 1) / 2 ≤ j := by omega
  rw [Fm_low A e _ (by omega), Fm_low A e ((p + 1) / 2) (by omega),
    Fm_low A e ((p' + 1) / 2) (by omega), Fm_low A e j hjA, Fm_low A e j' (by omega)]
  have hmm : Mlow A e ((j + j' + 1) / 2 / 2) + Mlow A e ((p + 1) / 2 / 2) =
      Mlow A e (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2) +
        Mlow A e (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) := by
    rcases le_total ((p + 1) / 2) ((j + j' + 1) / 2) with h | h
    · rw [min_eq_left h, max_eq_right h, add_comm]
    · rw [min_eq_right h, max_eq_left h]
  have hwj : max ((p + 1) / 2) ((j + j' + 1) / 2) ≤ j := max_le hrj hqj
  have huw := min_le_max (a := (p + 1) / 2) (b := (j + j' + 1) / 2)
  have hblock : Mlow A e (j / 2) = Mlow A e (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) +
      ∑ s ∈ Ico (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) (j / 2),
        min (1 + padicValNat 2 (A - s)) e := by
    unfold Mlow
    rw [sum_range_add_sum_Ico _ (by omega)]
  have hside : Mlow A e (j' / 2) = Mlow A e ((p' + 1) / 2 / 2) +
      ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2), min (1 + padicValNat 2 (A - s)) e := by
    unfold Mlow
    rw [sum_range_add_sum_Ico _ (by omega)]
  -- the local dominant of `[0, o)`
  have ho : 1 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 := by omega
  have hoA : min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 ≤ A := by
    have := min_le_left ((p + 1) / 2) ((j + j' + 1) / 2)
    omega
  have hne' : (range (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2)).Nonempty :=
    ⟨0, mem_range.2 (by omega)⟩
  obtain ⟨s0, hs0, hmax⟩ := exists_max_image (range (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2))
    (fun s => padicValNat 2 (A - s)) hne'
  rw [mem_range] at hs0
  have hup := mlow_upper A e _ s0 hoA hs0 (fun s hs => hmax s (mem_range.2 hs))
  have hmK : min (1 + padicValNat 2 (A - s0)) e = min (padicValNat 2 (A - s0) + 1) e := by
    rw [add_comm]
  have hK1 : 1 ≤ min (padicValNat 2 (A - s0) + 1) e := le_min (by omega) he1
  have hK8 : min (padicValNat 2 (A - s0) + 1) e ≤ 8 * s0 + 2 := by rw [← hmK]; exact hP3low s0 (by omega)
  have hP3s : ∀ s, s < s0 → min (1 + padicValNat 2 (s0 - s)) (min (padicValNat 2 (A - s0) + 1) e) ≤ 8 * s + 2 := by
    intro s hs
    have h1 := (dominant_exact A s s0 (by omega) (by omega) (by omega)
      (hmax s (mem_range.2 (by omega)))).1
    rw [if_pos (by omega)] at h1
    have h2 := hP3low s (by omega)
    rw [h1, min_shuffle] at h2
    exact h2
  have hblk := block_lower_exact A e s0 (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) (j / 2)
    (by have := min_le_max (a := (p + 1) / 2) (b := (j + j' + 1) / 2); omega) (by omega) (by omega)
  have hsideL : ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2),
      (if s = s0 then min (padicValNat 2 (A - s0) + 1) e else
        min (1 + padicValNat 2 (ndist s s0)) (min (padicValNat 2 (A - s0) + 1) e)) ≤
      ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2), min (1 + padicValNat 2 (A - s)) e := by
    apply sum_le_sum
    intro s hs
    rw [mem_Ico] at hs
    split_ifs with h
    · rw [h, hmK]
    · exact m_ge_dist A e s s0 (by omega) (by omega) h
  have hcore : (j + j' + 1) / 2 + 1 + min (padicValNat 2 (A - s0) + 1) e +
        Psic (min (padicValNat 2 (A - s0) + 1) e) s0 +
        Psic (min (padicValNat 2 (A - s0) + 1) e) (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) +
        Psic (min (padicValNat 2 (A - s0) + 1) e) (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) ≤
      3 * p / 2 + j + (3 * p' / 2 + j') + Psic (min (padicValNat 2 (A - s0) + 1) e) (j / 2 - 1 - s0) +
        ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2),
          (if s = s0 then min (padicValNat 2 (A - s0) + 1) e else
            min (1 + padicValNat 2 (ndist s s0)) (min (padicValNat 2 (A - s0) + 1) e)) := by
    by_cases hs3 : 3 ≤ s0
    · have hKc : min (padicValNat 2 (A - s0) + 1) e ≤ 6 * s0 + 4 := by
        rw [← hmK]; exact hcapl s0 hs3 (by omega)
      exact core_low_smallD_pure _ s0 p j p' j' hK1 hK8 hKc hP3s hj hp hj' hp' hjj hs0 hD
    · exact core_low_smallD_pure_s2 _ s0 p j p' j' hK1 hK8 (by omega) hP3s hj hp hj' hp' hjj hs0 hD
  rw [hmK] at hup
  generalize min ((p + 1) / 2) ((j + j' + 1) / 2) = u at *
  generalize max ((p + 1) / 2) ((j + j' + 1) / 2) = w at *
  omega

private lemma sum_v2_succ_hj (n : ℕ) :
    ∑ t ∈ range n, padicValNat 2 (t + 1) = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    ring

private lemma psic_le_two_hj (K x : ℕ) : Psic K x ≤ 2 * x := by
  have h1 : Psic K x ≤ ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) :=
    sum_le_sum fun _ _ => min_le_left _ _
  have h2 : ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) = x + padicValNat 2 x.factorial := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, sum_v2_succ_hj]
  have h3 := sub_one_mul_padicValNat_factorial (p := 2) x
  have h4 := Nat.digit_sum_le 2 x
  omega

private lemma Fm_mono_hj (A e k l : ℕ) (h : k ≤ l) : Fm A e k ≤ Fm A e l := by
  rw [← Fs_eq_Fm, ← Fs_eq_Fm]
  unfold Fs
  exact sum_le_sum_of_subset (range_mono h)

private lemma Fm_low_le_hj (A e k : ℕ) (hk : k ≤ 2 * A + 1) : Fm A e k ≤ 2 * A := by
  have : Fm A e k ≤ Fm A e (2 * A + 1) := Fm_mono_hj A e k _ hk
  have h2 : Fm A e (2 * A + 1) = Psic e A := by
    unfold Fm; rw [if_pos le_rfl, show (2 * A + 1) / 2 = A by omega, mlow_full_eq_psic]
  have := psic_le_two_hj e A
  omega

private lemma Fm_high_hj (A e k : ℕ) (hk : 2 * A + 2 ≤ k) :
    Fm A e k = Psic e A + e + Psic e ((k - (2 * A + 2)) / 2) := by
  unfold Fm; rw [if_neg (by omega), mlow_full_eq_psic, ghigh_eq_psic]

/-- `core_low` when `j > i*` (`u ≤ i*`): EliteDesk / next. -/
theorem core_low_highj (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 4)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hne : 0 < p + p') (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1)
    (hjA : 2 * A + 1 < j) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hjF := Fm_high_hj A e j (by omega)
  have hPA := psic_le_two_hj e A
  have hr'j' := Fm_mono_hj A e ((p' + 1) / 2) j' (by omega)
  have hqj : (j + j' + 1) / 2 ≤ j := by omega
  have hrj : (p + 1) / 2 ≤ j := by omega
  by_cases hq : (j + j' + 1) / 2 ≤ 2 * A + 1
  · have hFq := Fm_low_le_hj A e _ hq
    by_cases hr : (p + 1) / 2 ≤ 2 * A + 1
    · have hFr := Fm_low_le_hj A e _ hr
      omega
    · have hFr := Fm_high_hj A e ((p + 1) / 2) (by omega)
      have hm := psic_mono e (((p + 1) / 2 - (2 * A + 2)) / 2) ((j - (2 * A + 2)) / 2) (by omega)
      omega
  · have hFq := Fm_high_hj A e ((j + j' + 1) / 2) (by omega)
    have hm := psic_mono e (((j + j' + 1) / 2 - (2 * A + 2)) / 2) ((j - (2 * A + 2)) / 2) (by omega)
    have hr : (p + 1) / 2 ≤ 2 * A + 1 := by
      have := min_le_iff.mp hu
      omega
    have hFr := Fm_low_le_hj A e _ hr
    omega

/-- The rest of `core_low`: `D < o - 1` (CL4) or `j > i*`. -/
theorem core_low_rest (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 4)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hne : 0 < p + p') (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1)
    (hrest : ¬ (j ≤ 2 * A + 1 ∧ min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 ≤
      j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2)) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  by_cases hjA : j ≤ 2 * A + 1
  · exact core_low_smallD A e p j p' j' he1 hP3low hcapl hj hp hj' hp' hjj hjA (by omega)
  · exact core_low_highj A e p j p' j' he1 he hP3low hcapl hj hp hj' hp' hjj hne hu (by omega)

/-- `core_low` from CL3 and `core_low_rest` (same statement as `core_low` in Coupled.lean). -/
theorem core_low_full (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 4)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hne : 0 < p + p') (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  by_cases h : j ≤ 2 * A + 1 ∧ min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 ≤
      j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2
  · exact core_low_bigD A e p j p' j' he1 hP3low hj hp hj' hp' hjj hne hu h.1 h.2
  · exact core_low_rest A e p j p' j' he1 he hP3low hcapl hj hp hj' hp' hjj hne hu h

end KrawDev

/-!
# CH. Toward `core_high_lo` (`u > i*`, `j' ≤ i*`)

With `P = Ψc_e` (`Psic e`): above `i*`, `Fm k = P A + e + P (B k)`, `B k = (k - (2A+2)) / 2`
(`mlow_full_eq_psic`). `P` is monotone, superadditive and `P x ≤ 2x`.
* **CH1** `j' ≤ 1`: then `B j ≥ A`, so `P (B j) ≥ P A`, and the rest is linear
  (`e ≤ 8A + 2`, `P (B r) ≤ 2 B r`, `P (B q) ≤ 2 B q`).
-/

namespace KrawDev

open Finset

private lemma sum_v_succ_ch (n : ℕ) :
    ∑ t ∈ range n, padicValNat 2 (t + 1) = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    ring

/-- `Ψc_K x ≤ x + v₂ (x!) ≤ 2x`. -/
theorem psic_le_two (K x : ℕ) : Psic K x ≤ 2 * x := by
  have h1 : Psic K x ≤ ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) :=
    sum_le_sum fun _ _ => min_le_left _ _
  have h2 : ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) = x + padicValNat 2 x.factorial := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, sum_v_succ_ch]
  have h3 := padicValNat_two_factorial x
  omega

/-- Above `i*`: `Fm k = Ψc_e A + e + Ψc_e (B k)`. -/
theorem Fm_high_eq (A e k : ℕ) (hk : 2 * A + 2 ≤ k) :
    Fm A e k = Psic e A + e + Psic e ((k - (2 * A + 2)) / 2) := by
  unfold Fm
  rw [if_neg (by omega), mlow_full_eq_psic, ghigh_eq_psic]

/-- **CH1** `core_high_lo` for `j' ≤ 1`. -/
theorem core_high_lo_small (A e p j p' j' : ℕ) (he : e ≤ 8 * A + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) (hj'1 : j' ≤ 1) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hr : 2 * A + 2 ≤ (p + 1) / 2 := le_trans hu (min_le_left _ _)
  have hq : 2 * A + 2 ≤ (j + j' + 1) / 2 := le_trans hu (min_le_right _ _)
  have hlow : ∀ k, k ≤ 1 → Fm A e k = 0 := by
    intro k hk
    unfold Fm
    rw [if_pos (by omega), show k / 2 = 0 by omega]
    simp [Mlow]
  rw [Fm_high_eq A e _ hq, Fm_high_eq A e _ hr, Fm_high_eq A e j (by omega),
    hlow ((p' + 1) / 2) (by omega), hlow j' hj'1]
  have hBj : A ≤ (j - (2 * A + 2)) / 2 := by omega
  have hmono := psic_mono e A _ hBj
  have h2r := psic_le_two e (((p + 1) / 2 - (2 * A + 2)) / 2)
  have h2q := psic_le_two e (((j + j' + 1) / 2 - (2 * A + 2)) / 2)
  omega

end KrawDev

/-!
# CH-hi. core_high_hi (`u > i*`)

`core_high_hi` (`j' > i*`): every `F` value is beyond `i*` except possibly `F r'`; the `e` terms
cancel down to at most one copy, which `⌊3p'/2⌋ + j' ≥ 8A + 6` pays for (`p' ≥ 2r' - 1 ≥ 4A + 3`
when `r' > i*`). Everything else is linear because `Psic e x ≤ 2x`.
-/

namespace KrawDev

open Finset

theorem mlow_mono' (A e x y : ℕ) (h : x ≤ y) : Mlow A e x ≤ Mlow A e y := by
  unfold Mlow
  exact sum_le_sum_of_subset (range_mono h)

/-- **CH-hi** -/
theorem core_high_hi' (A e p j p' j' : ℕ) (_he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) (hj'A : 2 * A + 2 ≤ j') :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hr : 2 * A + 2 ≤ (p + 1) / 2 := le_trans hu (min_le_left _ _)
  have hq : 2 * A + 2 ≤ (j + j' + 1) / 2 := le_trans hu (min_le_right _ _)
  have hM : Psic e A ≤ 2 * A := psic_le_two e A
  rw [Fm_high_eq A e _ hq, Fm_high_eq A e _ hr, Fm_high_eq A e j (by omega), Fm_high_eq A e j' hj'A]
  have hGq : Psic e (((j + j' + 1) / 2 - (2 * A + 2)) / 2) ≤ Psic e ((j - (2 * A + 2)) / 2) :=
    psic_mono e _ _ (by omega)
  have hGr : Psic e (((p + 1) / 2 - (2 * A + 2)) / 2) ≤ 2 * ((((p + 1) / 2 - (2 * A + 2)) / 2)) :=
    psic_le_two e _
  by_cases hr' : (p' + 1) / 2 ≤ 2 * A + 1
  · have h1 : Fm A e ((p' + 1) / 2) ≤ Psic e A := by
      rw [← mlow_full_eq_psic]; unfold Fm; rw [if_pos hr']; exact mlow_mono' A e _ _ (by omega)
    omega
  · rw [Fm_high_eq A e _ (by omega)]
    have hGr' : Psic e (((p' + 1) / 2 - (2 * A + 2)) / 2) ≤
        2 * ((((p' + 1) / 2 - (2 * A + 2)) / 2)) := psic_le_two e _
    omega

end KrawDev

/-!
# GC1′. The coupled margin under the strengthened cap (P3′)

GC1 with only P3 is false (dev/kraw/scans/GC1_counterexample.md: two spikes at the P3 cap).
Under the cap `v₂(n - t) ≤ 3t/4 + 3` (t ≡ 4 mod 8), i.e. `v₂(m - i) ≤ 3i + 1` for odd `i ≥ 3`,
the primary spike satisfies `e ≤ 3 i* + 1 = 6A + 4`, which leaves slack `≥ i* - 3` against
every secondary spike (dev/kraw/scans/P3prime.md). This file assembles GC1′ from the cores:
`core_low_full` (CoreLow), `core_high_lo_small` (j' ≤ 1, CoreHigh), `core_high_lo_big`
(j' ≥ 2, below), `core_high_hi'` (CoreHighHi).
-/

namespace KrawDev

/-- **CH2** `core_high_lo` for `j' ≥ 2` under the cap `e ≤ 6A + 4`. -/
theorem core_high_lo_big (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (he' : e ≤ 6 * A + 4)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) (hj'A : j' ≤ 2 * A + 1)
    (hj'2 : 2 ≤ j') :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  -- With `e ≤ 6A + 4` the crude bounds `Ψ A ≤ 2A`, `Ψ B ≤ 2B`, `B ≤ Ψ B` suffice:
  -- the slack is `4Br + 3ρ + κ + ⌊3j'/2⌋ + Bj ≥ 0`.
  have hr : 2 * A + 2 ≤ (p + 1) / 2 := le_trans hu (min_le_left _ _)
  have hq : 2 * A + 2 ≤ (j + j' + 1) / 2 := le_trans hu (min_le_right _ _)
  rw [Fm_high_eq A e _ hq, Fm_high_eq A e _ hr, Fm_high_eq A e j (by omega)]
  have hside : Fm A e ((p' + 1) / 2) ≤ Fm A e j' := by
    unfold Fm
    rw [if_pos (by omega), if_pos hj'A]
    unfold Mlow
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hA := psic_le_two e A
  have hBq := psic_le_two e (((j + j' + 1) / 2 - (2 * A + 2)) / 2)
  have hBr := psic_le_two e (((p + 1) / 2 - (2 * A + 2)) / 2)
  have hBj : (j - (2 * A + 2)) / 2 ≤ Psic e ((j - (2 * A + 2)) / 2) := by
    rw [psic_formula e _ he1]
    omega
  omega

/-- **CH2s** `core_high_lo` for `j' ≥ 2` when `A ≤ 2` (no cap on `e`, only `e ≤ 8A + 2`):
`⌊3j'/2⌋ ≥ 3` absorbs the extra `e - (6A + 4) ≤ 2A - 2`. Needed for `hcap7`. -/
theorem core_high_lo_big_s2 (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hA2 : A ≤ 2)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j)
    (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) (hj'A : j' ≤ 2 * A + 1)
    (hj'2 : 2 ≤ j') :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hr : 2 * A + 2 ≤ (p + 1) / 2 := le_trans hu (min_le_left _ _)
  have hq : 2 * A + 2 ≤ (j + j' + 1) / 2 := le_trans hu (min_le_right _ _)
  rw [Fm_high_eq A e _ hq, Fm_high_eq A e _ hr, Fm_high_eq A e j (by omega)]
  have hside : Fm A e ((p' + 1) / 2) ≤ Fm A e j' := by
    unfold Fm
    rw [if_pos (by omega), if_pos hj'A]
    unfold Mlow
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hA := psic_le_two e A
  have hBq := psic_le_two e (((j + j' + 1) / 2 - (2 * A + 2)) / 2)
  have hBr := psic_le_two e (((p + 1) / 2 - (2 * A + 2)) / 2)
  have hBj : (j - (2 * A + 2)) / 2 ≤ Psic e ((j - (2 * A + 2)) / 2) := by
    rw [psic_formula e _ he1]
    omega
  omega

/-- **GC1′** -/
theorem coupled_margin_cap (A e : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2) (he' : e ≤ 6 * A + 4 ∨ A ≤ 2)
    (hP3 : ∀ i, 1 ≤ i → aseq A e i ≤ 4 * i - 2) (hcapA : ∀ i, 7 ≤ i → aseq A e i ≤ 3 * i + 1)
    (p j p' j' : ℕ) (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j')
    (hne : 0 < p + p') :
    (j + j' + 1) / 2 + Fs A e ((j + j' + 1) / 2) + 1 + Fs A e ((p + 1) / 2) +
        Fs A e ((p' + 1) / 2) ≤
      3 * p / 2 + j + Fs A e j + (3 * p' / 2 + j' + Fs A e j') := by
  wlog hjj : j' ≤ j generalizing p j p' j'
  · have := this p' j' p j hj' hp' hj hp (by omega) (by omega)
    rw [show j' + j = j + j' by ring] at this
    omega
  have hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2 := by
    intro s hs
    have := hP3 (2 * s + 1) (by omega)
    rw [aseq_low A e s hs] at this
    omega
  have hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 4 := by
    intro s hs3 hs
    have := hcapA (2 * s + 1) (by omega)
    rw [aseq_low A e s hs] at this
    omega
  simp only [Fs_eq_Fm]
  by_cases hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1
  · exact core_low_full A e p j p' j' he1 he hP3low hcapl hj hp hj' hp' hjj hne hu
  · by_cases hj'A : j' ≤ 2 * A + 1
    · by_cases hj'1 : j' ≤ 1
      · exact core_high_lo_small A e p j p' j' he hj hp hj' hp' hjj (by omega) hj'1
      · rcases he' with he' | hA2
        · exact core_high_lo_big A e p j p' j' he1 he he' hP3low hj hp hj' hp' hjj (by omega)
            hj'A (by omega)
        · exact core_high_lo_big_s2 A e p j p' j' he1 he hA2 hP3low hj hp hj' hp' hjj (by omega)
            hj'A (by omega)
    · exact core_high_hi' A e p j p' j' he1 he hj hp hj' hp' hjj (by omega) (by omega)

end KrawDev

/-!
# OR. The odd cores with a relaxed cap (`3 i + 4`) and a growth term

`coupled_margin_relaxed`: for `A ≥ 3`, the odd GC1 holds with the cap `e ≤ 6A + 7`,
`w s ≤ 6 s + 7` for `s ≥ 3`, and with a growth term `G` (`4 G ≤ p + p'`) added to the left side.
This is what the even case needs (M = m - 1 shift; `dev/kraw/tasks/even_GC1_task.md`).
-/

namespace KrawDev.Rlx

open Finset KrawDev

theorem psic_ge (K x : ℕ) (hK : 1 ≤ K) : x ≤ Psic K x := by
  rw [psic_formula K x hK]; exact Nat.le_add_right _ _

private lemma sum_v_succ_cl (n : ℕ) :
    ∑ t ∈ range n, padicValNat 2 (t + 1) = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    ring

theorem psic_le_two_sub (K x : ℕ) : x ≠ 0 → Psic K x + 1 ≤ 2 * x := by
  intro hx
  have h1 : Psic K x ≤ ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) :=
    sum_le_sum fun _ _ => min_le_left _ _
  have h2 : ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) = x + padicValNat 2 x.factorial := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, sum_v_succ_cl]
  have h3 := padicValNat_factorial_lt_of_ne_zero 2 hx
  omega

private lemma min_shuffle (a V e : ℕ) : min (1 + min a V) e = min (1 + a) (min (V + 1) e) := by
  simp only [min_def]
  split_ifs <;> omega

private lemma Fm_low (A e k : ℕ) (hk : k ≤ 2 * A + 1) : Fm A e k = Mlow A e (k / 2) := by
  unfold Fm
  rw [if_pos hk]

private lemma Mlow_mono (A e x y : ℕ) (h : x ≤ y) : Mlow A e x ≤ Mlow A e y :=
  sum_le_sum_of_subset (range_mono h)

set_option maxHeartbeats 8000000 in
/-- **CL3** `core_low` when the block is at least as long as the background
(`D = ⌊j/2⌋ - ⌊w/2⌋ ≥ o - 1`) and `j ≤ i*`. -/
theorem core_low_bigD (A e p j p' j' : ℕ) (he1 : 1 ≤ e)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ) (hG : 4 * G ≤ p + p')
    (hne : 0 < p + p') (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1)
    (hjA : j ≤ 2 * A + 1)
    (hD : min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 ≤
      j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hqj : (j + j' + 1) / 2 ≤ j := by omega
  have hrj : (p + 1) / 2 ≤ j := by omega
  rw [Fm_low A e _ (by omega), Fm_low A e ((p + 1) / 2) (by omega),
    Fm_low A e ((p' + 1) / 2) (by omega), Fm_low A e j hjA, Fm_low A e j' (by omega)]
  have hmm : Mlow A e ((j + j' + 1) / 2 / 2) + Mlow A e ((p + 1) / 2 / 2) =
      Mlow A e (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2) +
        Mlow A e (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) := by
    rcases le_total ((p + 1) / 2) ((j + j' + 1) / 2) with h | h
    · rw [min_eq_left h, max_eq_right h, add_comm]
    · rw [min_eq_right h, max_eq_left h]
  have hwj : max ((p + 1) / 2) ((j + j' + 1) / 2) ≤ j := max_le hrj hqj
  have hur := min_le_left ((p + 1) / 2) ((j + j' + 1) / 2)
  have huq := min_le_right ((p + 1) / 2) ((j + j' + 1) / 2)
  have hqw := le_max_right ((p + 1) / 2) ((j + j' + 1) / 2)
  have hrw := le_max_left ((p + 1) / 2) ((j + j' + 1) / 2)
  have huw := min_le_max (a := (p + 1) / 2) (b := (j + j' + 1) / 2)
  have hr'j' := Mlow_mono A e ((p' + 1) / 2 / 2) (j' / 2) (by omega)
  have hblock : Mlow A e (j / 2) = Mlow A e (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) +
      ∑ s ∈ Ico (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) (j / 2),
        min (1 + padicValNat 2 (A - s)) e := by
    unfold Mlow
    rw [sum_range_add_sum_Ico _ (by omega)]
  generalize min ((p + 1) / 2) ((j + j' + 1) / 2) = u at *
  generalize max ((p + 1) / 2) ((j + j' + 1) / 2) = w at *
  by_cases ho : u / 2 = 0
  · have h0 : Mlow A e (u / 2) = 0 := by rw [ho]; simp [Mlow]
    omega
  · have hne' : (range (u / 2)).Nonempty := ⟨0, mem_range.2 (by omega)⟩
    obtain ⟨s0, hs0, hmax⟩ :=
      exists_max_image (range (u / 2)) (fun s => padicValNat 2 (A - s)) hne'
    rw [mem_range] at hs0
    have hup := mlow_upper A e (u / 2) s0 (by omega) hs0 (fun s hs => hmax s (mem_range.2 hs))
    have hsup := psic_superadd (min (padicValNat 2 (A - s0) + 1) e) s0 (u / 2 - 1 - s0)
      (le_min (by omega) he1)
    rw [show s0 + (u / 2 - 1 - s0) = u / 2 - 1 by omega] at hsup
    have hlowb := mlow_block_lower A e s0 (w / 2) (j / 2) he1 (by omega) (by omega) (by omega)
    have hmono := psic_mono (min (padicValNat 2 (A - s0) + 1) e) (u / 2 - 1) (j / 2 - w / 2) hD
    have hm0 := hP3low s0 (by omega)
    have hm0c : 3 ≤ s0 → min (1 + padicValNat 2 (A - s0)) e ≤ 6 * s0 + 7 := fun hs3 =>
      hcapl s0 hs3 (by omega)
    have hKK1 : 1 ≤ min (padicValNat 2 (A - s0) + 1) e := le_min (by omega) he1
    have hsup2 := psic_superadd (min (padicValNat 2 (A - s0) + 1) e) (u / 2 - 1)
      (j / 2 - w / 2 - (u / 2 - 1)) hKK1
    rw [show u / 2 - 1 + (j / 2 - w / 2 - (u / 2 - 1)) = j / 2 - w / 2 by omega] at hsup2
    have hge := psic_ge (min (padicValNat 2 (A - s0) + 1) e) (j / 2 - w / 2 - (u / 2 - 1)) hKK1
    (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (j) with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h2 | h2 <;> rcases Nat.mod_two_eq_zero_or_one (j') with h3 | h3 <;> rcases Nat.mod_two_eq_zero_or_one (u) with h4 | h4 <;> rcases Nat.mod_two_eq_zero_or_one (w) with h5 | h5 <;> omega)

private lemma psic_le_two_cl (K x : ℕ) : Psic K x ≤ 2 * x := by
  have h1 : Psic K x ≤ ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) :=
    sum_le_sum fun _ _ => min_le_left _ _
  have h2 : ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) = x + padicValNat 2 x.factorial := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, sum_v_succ_cl]
  have h3 := padicValNat_two_factorial x
  omega

set_option maxHeartbeats 8000000 in
/-- **CL4 (pure core, `D < o - 1`)**: everything relative to the local dominant `s0` of `[0, o)`,
with `K = m_{s0} = min (1 + v₂ (A - s0)) e`. Checked in C (`dev/kraw/scans`): full search `j ≤ 200`
(all `s0 < o`, `K ≤ 8 s0 + 2`), targeted `j` near `1024, 2048, 4096, 8192` (`s0 ≥ o - 3`,
`K ≥ 8 s0 - 6`, `j' ≤ 12`): min slack `2` (e.g. `p = 2055, j = 2048, p' = j' = 7, s0 = 513,
K = 4106`). Both the P3 constraint below `s0` and the exact `j'`-side are needed: without them it
fails at `s0 = 32, K = 258` and at `s0 = 257, K = 2058, j' = 4`. **It is false with only `K ≤ 8 s0 + 2`** (local dominant at the P3 cap plus a
secondary spike: `s0 = 2 + 2^17`, `K = 8 s0 + 2` gives `-3`); under the cap `K ≤ 6 s0 + 4` the slack
is `≥ 2 s0 - 2` (`dev/kraw/scans/cl4_big.py`). -/
theorem core_low_smallD_pure (K s0 p j p' j' : ℕ) (hK1 : 1 ≤ K) (hK : K ≤ 8 * s0 + 2)
    (hKc : K ≤ 6 * s0 + 7)
    (hP3s : ∀ s, s < s0 → min (1 + padicValNat 2 (s0 - s)) K ≤ 8 * s + 2)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ) (hG : 4 * G ≤ p + p')
    (hs0 : s0 < min ((p + 1) / 2) ((j + j' + 1) / 2) / 2)
    (hD : j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 <
      min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1) :
    (j + j' + 1) / 2 + 1 + K + Psic K s0 +
        Psic K (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) +
        Psic K (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) + G ≤
      3 * p / 2 + j + (3 * p' / 2 + j') + Psic K (j / 2 - 1 - s0) +
        ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2),
          (if s = s0 then K else min (1 + padicValNat 2 (ndist s s0)) K) := by
  -- With `K ≤ 6 s0 + 4` crude bounds suffice: `Ψc ≤ 2x`, the block term dominates the `w'`-term
  -- (`w ≤ j`), and `j + j' ≥ 2q - 1 ≥ 4o - 1`, `p ≥ j`.
  have hqj : (j + j' + 1) / 2 ≤ j := by omega
  have hrj : (p + 1) / 2 ≤ j := by omega
  have hwj : max ((p + 1) / 2) ((j + j' + 1) / 2) ≤ j := max_le hrj hqj
  have hur := min_le_left ((p + 1) / 2) ((j + j' + 1) / 2)
  have huq := min_le_right ((p + 1) / 2) ((j + j' + 1) / 2)
  have hsup := psic_superadd K s0 (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) hK1
  rw [show s0 + (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) =
    min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 by omega] at hsup
  have hlt := psic_le_two_sub K (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1)
  have hblk := psic_superadd K (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0)
    (j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) hK1
  rw [show max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0 +
    (j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) = j / 2 - 1 - s0 by omega] at hblk
  have hge := psic_ge K (j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) hK1
  have hside : j' / 2 - (p' + 1) / 2 / 2 ≤ ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2),
      (if s = s0 then K else min (1 + padicValNat 2 (ndist s s0)) K) := by
    have h1 := Finset.card_nsmul_le_sum (Ico ((p' + 1) / 2 / 2) (j' / 2))
      (fun s => if s = s0 then K else min (1 + padicValNat 2 (ndist s s0)) K) 1 (by
        intro s _
        split_ifs
        · exact hK1
        · exact le_min (by omega) hK1)
    simpa using h1
  have huw := min_le_max (a := (p + 1) / 2) (b := (j + j' + 1) / 2)
  have hqw := le_max_right ((p + 1) / 2) ((j + j' + 1) / 2)
  have hrw := le_max_left ((p + 1) / 2) ((j + j' + 1) / 2)
  have hsum : min ((p + 1) / 2) ((j + j' + 1) / 2) + max ((p + 1) / 2) ((j + j' + 1) / 2) =
      (p + 1) / 2 + (j + j' + 1) / 2 := min_add_max _ _
  generalize min ((p + 1) / 2) ((j + j' + 1) / 2) = u at *
  generalize max ((p + 1) / 2) ((j + j' + 1) / 2) = w at *
  (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (j) with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h2 | h2 <;> rcases Nat.mod_two_eq_zero_or_one (j') with h3 | h3 <;> rcases Nat.mod_two_eq_zero_or_one (u) with h4 | h4 <;> rcases Nat.mod_two_eq_zero_or_one (w) with h5 | h5 <;> omega)

/-- `core_low` when `j ≤ i*` and `D < o - 1`, from CL4. -/
theorem core_low_smallD (A e p j p' j' : ℕ) (he1 : 1 ≤ e)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ) (hG : 4 * G ≤ p + p')
    (hjA : j ≤ 2 * A + 1)
    (hD : j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 <
      min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hqj : (j + j' + 1) / 2 ≤ j := by omega
  have hrj : (p + 1) / 2 ≤ j := by omega
  rw [Fm_low A e _ (by omega), Fm_low A e ((p + 1) / 2) (by omega),
    Fm_low A e ((p' + 1) / 2) (by omega), Fm_low A e j hjA, Fm_low A e j' (by omega)]
  have hmm : Mlow A e ((j + j' + 1) / 2 / 2) + Mlow A e ((p + 1) / 2 / 2) =
      Mlow A e (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2) +
        Mlow A e (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) := by
    rcases le_total ((p + 1) / 2) ((j + j' + 1) / 2) with h | h
    · rw [min_eq_left h, max_eq_right h, add_comm]
    · rw [min_eq_right h, max_eq_left h]
  have hwj : max ((p + 1) / 2) ((j + j' + 1) / 2) ≤ j := max_le hrj hqj
  have huw := min_le_max (a := (p + 1) / 2) (b := (j + j' + 1) / 2)
  have hblock : Mlow A e (j / 2) = Mlow A e (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) +
      ∑ s ∈ Ico (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) (j / 2),
        min (1 + padicValNat 2 (A - s)) e := by
    unfold Mlow
    rw [sum_range_add_sum_Ico _ (by omega)]
  have hside : Mlow A e (j' / 2) = Mlow A e ((p' + 1) / 2 / 2) +
      ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2), min (1 + padicValNat 2 (A - s)) e := by
    unfold Mlow
    rw [sum_range_add_sum_Ico _ (by omega)]
  -- the local dominant of `[0, o)`
  have ho : 1 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 := by omega
  have hoA : min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 ≤ A := by
    have := min_le_left ((p + 1) / 2) ((j + j' + 1) / 2)
    omega
  have hne' : (range (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2)).Nonempty :=
    ⟨0, mem_range.2 (by omega)⟩
  obtain ⟨s0, hs0, hmax⟩ := exists_max_image (range (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2))
    (fun s => padicValNat 2 (A - s)) hne'
  rw [mem_range] at hs0
  have hup := mlow_upper A e _ s0 hoA hs0 (fun s hs => hmax s (mem_range.2 hs))
  have hmK : min (1 + padicValNat 2 (A - s0)) e = min (padicValNat 2 (A - s0) + 1) e := by
    rw [add_comm]
  have hK1 : 1 ≤ min (padicValNat 2 (A - s0) + 1) e := le_min (by omega) he1
  have hK8 : min (padicValNat 2 (A - s0) + 1) e ≤ 8 * s0 + 2 := by rw [← hmK]; exact hP3low s0 (by omega)
  have hP3s : ∀ s, s < s0 → min (1 + padicValNat 2 (s0 - s)) (min (padicValNat 2 (A - s0) + 1) e) ≤ 8 * s + 2 := by
    intro s hs
    have h1 := (dominant_exact A s s0 (by omega) (by omega) (by omega)
      (hmax s (mem_range.2 (by omega)))).1
    rw [if_pos (by omega)] at h1
    have h2 := hP3low s (by omega)
    rw [h1, min_shuffle] at h2
    exact h2
  have hblk := block_lower_exact A e s0 (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2) (j / 2)
    (by have := min_le_max (a := (p + 1) / 2) (b := (j + j' + 1) / 2); omega) (by omega) (by omega)
  have hsideL : ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2),
      (if s = s0 then min (padicValNat 2 (A - s0) + 1) e else
        min (1 + padicValNat 2 (ndist s s0)) (min (padicValNat 2 (A - s0) + 1) e)) ≤
      ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2), min (1 + padicValNat 2 (A - s)) e := by
    apply sum_le_sum
    intro s hs
    rw [mem_Ico] at hs
    split_ifs with h
    · rw [h, hmK]
    · exact m_ge_dist A e s s0 (by omega) (by omega) h
  have hcore : (j + j' + 1) / 2 + 1 + min (padicValNat 2 (A - s0) + 1) e +
        Psic (min (padicValNat 2 (A - s0) + 1) e) s0 +
        Psic (min (padicValNat 2 (A - s0) + 1) e) (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) +
        Psic (min (padicValNat 2 (A - s0) + 1) e) (max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 - s0) + G ≤
      3 * p / 2 + j + (3 * p' / 2 + j') + Psic (min (padicValNat 2 (A - s0) + 1) e) (j / 2 - 1 - s0) +
        ∑ s ∈ Ico ((p' + 1) / 2 / 2) (j' / 2),
          (if s = s0 then min (padicValNat 2 (A - s0) + 1) e else
            min (1 + padicValNat 2 (ndist s s0)) (min (padicValNat 2 (A - s0) + 1) e)) := by
    have hKc : min (padicValNat 2 (A - s0) + 1) e ≤ 6 * s0 + 7 := by
      by_cases hs3 : 3 ≤ s0
      · rw [← hmK]; exact hcapl s0 hs3 (by omega)
      · omega
    exact core_low_smallD_pure _ s0 p j p' j' hK1 hK8 hKc hP3s hj hp hj' hp' hjj G hG hs0 hD
  rw [hmK] at hup
  generalize min ((p + 1) / 2) ((j + j' + 1) / 2) = u at *
  generalize max ((p + 1) / 2) ((j + j' + 1) / 2) = w at *
  omega

private lemma sum_v2_succ_hj (n : ℕ) :
    ∑ t ∈ range n, padicValNat 2 (t + 1) = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    ring

private lemma psic_le_two_hj (K x : ℕ) : Psic K x ≤ 2 * x := by
  have h1 : Psic K x ≤ ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) :=
    sum_le_sum fun _ _ => min_le_left _ _
  have h2 : ∑ t ∈ range x, (1 + padicValNat 2 (t + 1)) = x + padicValNat 2 x.factorial := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, sum_v2_succ_hj]
  have h3 := sub_one_mul_padicValNat_factorial (p := 2) x
  have h4 := Nat.digit_sum_le 2 x
  omega

private lemma Fm_mono_hj (A e k l : ℕ) (h : k ≤ l) : Fm A e k ≤ Fm A e l := by
  rw [← Fs_eq_Fm, ← Fs_eq_Fm]
  unfold Fs
  exact sum_le_sum_of_subset (range_mono h)

private lemma Fm_low_le_hj (A e k : ℕ) (hk : k ≤ 2 * A + 1) : Fm A e k ≤ Psic e A := by
  have : Fm A e k ≤ Fm A e (2 * A + 1) := Fm_mono_hj A e k _ hk
  have h2 : Fm A e (2 * A + 1) = Psic e A := by
    unfold Fm; rw [if_pos le_rfl, show (2 * A + 1) / 2 = A by omega, mlow_full_eq_psic]
  omega

private lemma Fm_high_hj (A e k : ℕ) (hk : 2 * A + 2 ≤ k) :
    Fm A e k = Psic e A + e + Psic e ((k - (2 * A + 2)) / 2) := by
  unfold Fm; rw [if_neg (by omega), mlow_full_eq_psic, ghigh_eq_psic]

/-- `core_low` when `j > i*` (`u ≤ i*`): EliteDesk / next. -/
theorem core_low_highj (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ) (hG : 4 * G ≤ p + p')
    (hne : 0 < p + p') (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1)
    (hjA : 2 * A + 1 < j) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hjF := Fm_high_hj A e j (by omega)
  have hPA := psic_le_two_hj e A
  have hr'j' := Fm_mono_hj A e ((p' + 1) / 2) j' (by omega)
  have hqj : (j + j' + 1) / 2 ≤ j := by omega
  have hrj : (p + 1) / 2 ≤ j := by omega
  by_cases hq : (j + j' + 1) / 2 ≤ 2 * A + 1
  · have hFq := Fm_low_le_hj A e _ hq
    by_cases hr : (p + 1) / 2 ≤ 2 * A + 1
    · have hFr := Fm_low_le_hj A e _ hr
      omega
    · have hFr := Fm_high_hj A e ((p + 1) / 2) (by omega)
      have hm := psic_mono e (((p + 1) / 2 - (2 * A + 2)) / 2) ((j - (2 * A + 2)) / 2) (by omega)
      omega
  · have hFq := Fm_high_hj A e ((j + j' + 1) / 2) (by omega)
    have hm := psic_mono e (((j + j' + 1) / 2 - (2 * A + 2)) / 2) ((j - (2 * A + 2)) / 2) (by omega)
    have hr : (p + 1) / 2 ≤ 2 * A + 1 := by
      have := min_le_iff.mp hu
      omega
    have hFr := Fm_low_le_hj A e _ hr
    omega

/-- The rest of `core_low`: `D < o - 1` (CL4) or `j > i*`. -/
theorem core_low_rest (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ) (hG : 4 * G ≤ p + p')
    (hne : 0 < p + p') (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1)
    (hrest : ¬ (j ≤ 2 * A + 1 ∧ min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 ≤
      j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2)) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  by_cases hjA : j ≤ 2 * A + 1
  · exact core_low_smallD A e p j p' j' he1 hP3low hcapl hj hp hj' hp' hjj G hG hjA (by omega)
  · exact core_low_highj A e p j p' j' he1 he hP3low hcapl hj hp hj' hp' hjj G hG hne hu (by omega)

/-- `core_low` from CL3 and `core_low_rest` (same statement as `core_low` in Coupled.lean). -/
theorem core_low_full (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ) (hG : 4 * G ≤ p + p')
    (hne : 0 < p + p') (hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  by_cases h : j ≤ 2 * A + 1 ∧ min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1 ≤
      j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2
  · exact core_low_bigD A e p j p' j' he1 hP3low hcapl hj hp hj' hp' hjj G hG hne hu h.1 h.2
  · exact core_low_rest A e p j p' j' he1 he hP3low hcapl hj hp hj' hp' hjj G hG hne hu h



end KrawDev.Rlx

/-!
# ORH. The odd high cores with the relaxed cap and a growth term (see OddRelaxed.lean)
-/

namespace KrawDev.Rlx

open Finset KrawDev

set_option maxHeartbeats 8000000 in
/-- **CH1** `core_high_lo` for `j' ≤ 1`. -/
theorem core_high_lo_small (A e p j p' j' : ℕ) (he : e ≤ 8 * A + 2) (he' : e ≤ 6 * A + 7)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ) (hG : 4 * G ≤ p + p')
    (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) (hj'1 : j' ≤ 1) :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hr : 2 * A + 2 ≤ (p + 1) / 2 := le_trans hu (min_le_left _ _)
  have hq : 2 * A + 2 ≤ (j + j' + 1) / 2 := le_trans hu (min_le_right _ _)
  have hlow : ∀ k, k ≤ 1 → Fm A e k = 0 := by
    intro k hk
    unfold Fm
    rw [if_pos (by omega), show k / 2 = 0 by omega]
    simp [Mlow]
  rw [Fm_high_eq A e _ hq, Fm_high_eq A e _ hr, Fm_high_eq A e j (by omega),
    hlow ((p' + 1) / 2) (by omega), hlow j' hj'1]
  have hBj : A ≤ (j - (2 * A + 2)) / 2 := by omega
  have hmono := psic_mono e A _ hBj
  have h2r := psic_le_two e (((p + 1) / 2 - (2 * A + 2)) / 2)
  have h2q := psic_le_two e (((j + j' + 1) / 2 - (2 * A + 2)) / 2)
  (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (j) with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h2 | h2 <;> rcases Nat.mod_two_eq_zero_or_one (j') with h3 | h3 <;> rcases Nat.mod_two_eq_zero_or_one (((p + 1) / 2 - (2 * A + 2))) with h4 | h4 <;> rcases Nat.mod_two_eq_zero_or_one (((j + j' + 1) / 2 - (2 * A + 2))) with h5 | h5 <;> rcases Nat.mod_two_eq_zero_or_one ((j - (2 * A + 2))) with h6 | h6 <;> omega)



theorem padicValNat_add_two_le (A : ℕ) (hA : 3 ≤ A) : padicValNat 2 A + 2 ≤ A := by
  have hA0 : A ≠ 0 := by omega
  have h1 : 2 ^ padicValNat 2 A ∣ A := pow_padicValNat_dvd
  have h2 : 2 ^ padicValNat 2 A ≤ A := Nat.le_of_dvd (by omega) h1
  have key : ∀ v : ℕ, 2 ≤ v → v + 2 ≤ 2 ^ v := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => norm_num
    | succ v hv ih => rw [pow_succ]; omega
  by_cases hv : 2 ≤ padicValNat 2 A
  · have := key _ hv; omega
  · omega

theorem psic_succ_le (K x : ℕ) : Psic K (x + 1) ≤ Psic K x + (1 + padicValNat 2 (x + 1)) := by
  unfold Psic
  rw [sum_range_succ]
  have := min_le_left (1 + padicValNat 2 (x + 1)) K
  omega

set_option maxHeartbeats 8000000 in
/-- **CH2** `core_high_lo` for `j' ≥ 2` under the relaxed cap `e ≤ 6A + 7` (needs `A ≥ 3`). -/
theorem core_high_lo_big (A e p j p' j' : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2)
    (he' : e ≤ 6 * A + 7)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ)
    (hG : 4 * G ≤ p + p')
    (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) (hj'A : j' ≤ 2 * A + 1)
    (hj'2 : 2 ≤ j') :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hr : 2 * A + 2 ≤ (p + 1) / 2 := le_trans hu (min_le_left _ _)
  have hq : 2 * A + 2 ≤ (j + j' + 1) / 2 := le_trans hu (min_le_right _ _)
  rw [Fm_high_eq A e _ hq, Fm_high_eq A e _ hr, Fm_high_eq A e j (by omega)]
  have hside : Fm A e ((p' + 1) / 2) ≤ Fm A e j' := by
    unfold Fm
    rw [if_pos (by omega), if_pos hj'A]
    unfold Mlow
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hA : A ≠ 0 → Psic e A + 1 ≤ 2 * A := psic_le_two_sub e A
  have hBq := psic_le_two e (((j + j' + 1) / 2 - (2 * A + 2)) / 2)
  have hBr := psic_le_two e (((p + 1) / 2 - (2 * A + 2)) / 2)
  have hBj : (j - (2 * A + 2)) / 2 ≤ Psic e ((j - (2 * A + 2)) / 2) := psic_ge e _ he1
  have hstep : 1 ≤ A → Psic e A ≤ Psic e (A - 1) + (1 + padicValNat 2 A) := fun hA1 => by
    have := psic_succ_le e (A - 1)
    rwa [show A - 1 + 1 = A by omega] at this
  have hv : 3 ≤ A → padicValNat 2 A + 2 ≤ A := padicValNat_add_two_le A
  have hjm : A - 1 ≤ (j - (2 * A + 2)) / 2 → Psic e (A - 1) ≤ Psic e ((j - (2 * A + 2)) / 2) :=
    fun h => psic_mono e _ _ h
  (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (j) with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h2 | h2 <;> rcases Nat.mod_two_eq_zero_or_one (j') with h3 | h3 <;> rcases Nat.mod_two_eq_zero_or_one (((p + 1) / 2 - (2 * A + 2))) with h4 | h4 <;> rcases Nat.mod_two_eq_zero_or_one (((j + j' + 1) / 2 - (2 * A + 2))) with h5 | h5 <;> rcases Nat.mod_two_eq_zero_or_one ((j - (2 * A + 2))) with h6 | h6 <;> omega)

set_option maxHeartbeats 8000000 in
/-- **CH-hi** (`j' > i*`) with the growth term. -/
theorem core_high_hi' (A e p j p' j' : ℕ) (_he1 : 1 ≤ e) (he : e ≤ 8 * A + 2) (he' : e ≤ 6 * A + 7)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (G : ℕ)
    (hG : 4 * G ≤ p + p')
    (hu : 2 * A + 2 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2)) (hj'A : 2 * A + 2 ≤ j') :
    (j + j' + 1) / 2 + Fm A e ((j + j' + 1) / 2) + 1 + Fm A e ((p + 1) / 2) +
        Fm A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fm A e j + (3 * p' / 2 + j' + Fm A e j') := by
  have hr : 2 * A + 2 ≤ (p + 1) / 2 := le_trans hu (min_le_left _ _)
  have hq : 2 * A + 2 ≤ (j + j' + 1) / 2 := le_trans hu (min_le_right _ _)
  have hM : Psic e A ≤ 2 * A := psic_le_two e A
  rw [Fm_high_eq A e _ hq, Fm_high_eq A e _ hr, Fm_high_eq A e j (by omega),
    Fm_high_eq A e j' hj'A]
  have hGq : Psic e (((j + j' + 1) / 2 - (2 * A + 2)) / 2) ≤ Psic e ((j - (2 * A + 2)) / 2) :=
    psic_mono e _ _ (by omega)
  have hGr : Psic e (((p + 1) / 2 - (2 * A + 2)) / 2) ≤ 2 * ((((p + 1) / 2 - (2 * A + 2)) / 2)) :=
    psic_le_two e _
  have hGj' := psic_ge e ((j' - (2 * A + 2)) / 2) _he1
  by_cases hr' : (p' + 1) / 2 ≤ 2 * A + 1
  · have h1 : Fm A e ((p' + 1) / 2) ≤ Psic e A := by
      rw [← mlow_full_eq_psic]; unfold Fm; rw [if_pos hr']; exact mlow_mono' A e _ _ (by omega)
    (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (j) with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h2 | h2 <;> rcases Nat.mod_two_eq_zero_or_one (j') with h3 | h3 <;> rcases Nat.mod_two_eq_zero_or_one (((p + 1) / 2 - (2 * A + 2))) with h4 | h4 <;> rcases Nat.mod_two_eq_zero_or_one ((j' - (2 * A + 2))) with h5 | h5 <;> omega)
  · rw [Fm_high_eq A e _ (by omega)]
    have hGr' : Psic e (((p' + 1) / 2 - (2 * A + 2)) / 2) ≤
        2 * ((((p' + 1) / 2 - (2 * A + 2)) / 2)) := psic_le_two e _
    (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (j) with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h2 | h2 <;> rcases Nat.mod_two_eq_zero_or_one (j') with h3 | h3 <;> rcases Nat.mod_two_eq_zero_or_one (((p + 1) / 2 - (2 * A + 2))) with h4 | h4 <;> rcases Nat.mod_two_eq_zero_or_one ((j' - (2 * A + 2))) with h5 | h5 <;> rcases Nat.mod_two_eq_zero_or_one (((p' + 1) / 2 - (2 * A + 2))) with h6 | h6 <;> omega)

end KrawDev.Rlx

/-!
# ORF. `coupled_margin_relaxed`: odd GC1 with the cap `3 i + 4` and a growth term (needs `A ≥ 3`)
-/

namespace KrawDev.Rlx

open Finset KrawDev

theorem coupled_margin_relaxed (A e : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2) (he' : e ≤ 6 * A + 7)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7)
    (p j p' j' : ℕ) (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j')
    (hne : 0 < p + p') (G : ℕ) (hG : 4 * G ≤ p + p') :
    (j + j' + 1) / 2 + Fs A e ((j + j' + 1) / 2) + 1 + Fs A e ((p + 1) / 2) +
        Fs A e ((p' + 1) / 2) + G ≤
      3 * p / 2 + j + Fs A e j + (3 * p' / 2 + j' + Fs A e j') := by
  wlog hjj : j' ≤ j generalizing p j p' j'
  · have := this p' j' p j hj' hp' hj hp (by omega) (by omega) (by omega)
    rw [show j' + j = j + j' by ring] at this
    omega
  simp only [Fs_eq_Fm]
  by_cases hu : min ((p + 1) / 2) ((j + j' + 1) / 2) ≤ 2 * A + 1
  · exact core_low_full A e p j p' j' he1 he hP3low hcapl hj hp hj' hp' hjj G hG hne hu
  · by_cases hj'A : j' ≤ 2 * A + 1
    · by_cases hj'1 : j' ≤ 1
      · exact core_high_lo_small A e p j p' j' he he' hj hp hj' hp' hjj G hG (by omega) hj'1
      · exact core_high_lo_big A e p j p' j' he1 he he' hj hp hj' hp' hjj G hG (by omega)
          hj'A (by omega)
    · exact core_high_hi' A e p j p' j' he1 he he' hj hp hj' hp' hjj G hG (by omega) (by omega)

end KrawDev.Rlx

/-!
# GM. The general margin inequality (odd `m`)

`F k = v₂ (m (m-1) ⋯ (m-k+1))`. With the exact margin identity (G1, G2), every non-leading term of
`∑_S N S h N Sᶜ g` beats the leading valuation iff
`E = ∑_s [⌊3p_s/2⌋ + j_s + F j_s - F ⌈p_s/2⌉] - ⌈J/2⌉ - F ⌈J/2⌉ ≥ 1`.
**GM1** proves `E ≥ 1` from `P3 : v₂(m - i) ≤ 4i - 2` (checked numerically on 3,586 odd `m`
satisfying P3, including extreme lopsided ones; worst case `E = 1`).
**GM2** derives P3 from the weight condition via G4 (`i` odd) or parity (`i` even).
-/

namespace KrawDev

/-- On a window `[0, K)` with `K ≤ m`, the valuations `v₂(m - i)` agree with a model sequence
`aseq A e` satisfying the hypotheses of GC1. -/
theorem window_model (m : ℕ) (hm : m % 2 = 1)
    (hP3 : ∀ i, 1 ≤ i → i < m → padicValNat 2 (m - i) ≤ 4 * i - 2)
    (hcap : ∀ i, 7 ≤ i → i % 2 = 1 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1) (K : ℕ) (hK : K ≤ m) :
    ∃ A e, 1 ≤ e ∧ e ≤ 8 * A + 2 ∧ (e ≤ 6 * A + 4 ∨ A ≤ 2) ∧ (∀ i, 1 ≤ i → aseq A e i ≤ 4 * i - 2) ∧
      (∀ i, 7 ≤ i → aseq A e i ≤ 3 * i + 1) ∧
      ∀ k ≤ K, padicValNat 2 (m.descFactorial k) = Fs A e k := by
  -- it suffices to match the sequences on the window
  suffices hseq : ∃ A e, 1 ≤ e ∧ e ≤ 8 * A + 2 ∧ (e ≤ 6 * A + 4 ∨ A ≤ 2) ∧ (∀ i, 1 ≤ i → aseq A e i ≤ 4 * i - 2) ∧
      (∀ i, 7 ≤ i → aseq A e i ≤ 3 * i + 1) ∧ ∀ i < K, padicValNat 2 (m - i) = aseq A e i by
    obtain ⟨A, e, h1, h2, h2', h3, h3', h4⟩ := hseq
    refine ⟨A, e, h1, h2, h2', h3, h3', fun k hk => ?_⟩
    rw [descFactorial_padicVal_sum m k (by omega), Fs]
    exact Finset.sum_congr rfl fun i hi => h4 i (by simp at hi; omega)
  by_cases hK2 : K ≤ 1
  · refine ⟨0, 1, le_refl _, by norm_num, Or.inr (by norm_num), ?_, ?_, ?_⟩
    · intro i hi
      unfold aseq
      split_ifs with h1 h2
      · omega
      · have : min (padicValNat 2 (ndist i (2 * 0 + 1))) 1 ≤ 1 := min_le_right _ _
        omega
      · omega
    · intro i hi
      unfold aseq
      split_ifs with h1 h2
      · omega
      · have : min (padicValNat 2 (ndist i (2 * 0 + 1))) 1 ≤ 1 := min_le_right _ _
        omega
      · omega
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have h0 : padicValNat 2 m = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
      simp [aseq, h0]
  · -- dominant odd index on the window
    have hne : ((Finset.range K).filter (fun i => i % 2 = 1)).Nonempty :=
      ⟨1, by simp; omega⟩
    obtain ⟨is, his, hmax⟩ := Finset.exists_max_image _ (fun i => padicValNat 2 (m - i)) hne
    simp only [Finset.mem_filter, Finset.mem_range] at his
    obtain ⟨A, hA⟩ : ∃ A, is = 2 * A + 1 := ⟨is / 2, by omega⟩
    set e := padicValNat 2 (m - is) with he
    have hm2 : 2 ≤ m := by omega
    have he1 : 1 ≤ e := by
      have h1 := hmax 1 (by simp; omega)
      have : 1 ≤ padicValNat 2 (m - 1) :=
        one_le_padicValNat_of_dvd (by omega) (by omega)
      omega
    have he8 : e ≤ 8 * A + 2 := by
      have := hP3 is (by omega) (by omega)
      omega
    have hmatch : ∀ i < K, padicValNat 2 (m - i) = aseq A e i := by
      intro i hi
      unfold aseq
      split_ifs with h1 h2
      · rw [h1, ← hA]
      · have hle := hmax i (by simp; omega)
        have hd := (dominant_exact m i is (by omega) (by omega) (by omega) hle).1
        rw [hd, ← he]
        simp only [ndist, ← hA]
      · exact padicVal_even_index m i hm (by omega) (by omega)
    have he6 : e ≤ 6 * A + 4 ∨ A ≤ 2 := by
      by_cases hA : A ≤ 2
      · exact Or.inr hA
      · have := hcap is (by omega) (by omega) (by omega)
        left; omega
    refine ⟨A, e, he1, he8, he6, ?_, ?_, hmatch⟩
    · intro i hi
      by_cases hiK : i < K
      · rw [← hmatch i hiK]
        exact hP3 i hi (by omega)
      · unfold aseq
        split_ifs with h1 h2
        · omega
        · have : min (padicValNat 2 (ndist i (2 * A + 1))) e ≤ e := min_le_right _ _
          omega
        · omega
    · intro i hi
      by_cases hiK : i < K
      · rw [← hmatch i hiK]
        by_cases hi2 : i % 2 = 0
        · rw [padicVal_even_index m i hm hi2 (by omega)]
          omega
        · exact hcap i hi (by omega) (by omega)
      · unfold aseq
        split_ifs with h1 h2
        · omega
        · have : min (padicValNat 2 (ndist i (2 * A + 1))) e ≤ e := min_le_right _ _
          omega
        · omega

set_option maxHeartbeats 1000000 in
/-- **GM1** (from GC1 via `window_model`). -/
theorem margin_gen (m : ℕ) (hm : m % 2 = 1)
    (hP3 : ∀ i, 1 ≤ i → i < m → padicValNat 2 (m - i) ≤ 4 * i - 2)
    (hcap : ∀ i, 7 ≤ i → i % 2 = 1 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    (p j p' j' : ℕ) (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j')
    (hjm : j ≤ m) (hjm' : j' ≤ m) (hne : 0 < p + p') :
    (j + j' + 1) / 2 + padicValNat 2 (m.descFactorial ((j + j' + 1) / 2)) + 1 +
        padicValNat 2 (m.descFactorial ((p + 1) / 2)) +
        padicValNat 2 (m.descFactorial ((p' + 1) / 2)) ≤
      3 * p / 2 + j + padicValNat 2 (m.descFactorial j) +
        (3 * p' / 2 + j' + padicValNat 2 (m.descFactorial j')) := by
  obtain ⟨A, e, he1, he, he6, hP3', hcapA, hF⟩ :=
    window_model m hm hP3 hcap (max j j') (max_le hjm hjm')
  have h := coupled_margin_cap A e he1 he he6 hP3' hcapA p j p' j' hj hp hj' hp' hne
  rw [hF _ (by omega), hF _ (by omega), hF _ (by omega), hF _ (by omega), hF _ (by omega)]
  exact h

/-- **GM2** P3 from the weight condition (`n = 4m`, `m` odd). -/
theorem p3_of_weights (m : ℕ) (hm : m % 2 = 1)
    (hw : ∀ l, 1 ≤ l → l ≤ 4 * m - 1 → padicValNat 2 ((4 * m - 1).choose l) + 2 ≤ l + l % 2) :
    ∀ i, 1 ≤ i → i < m → padicValNat 2 (m - i) ≤ 4 * i - 2 := by
  intro i hi1 him
  rcases Nat.even_or_odd i with he | ho
  · -- `i` even: `m - i` is odd
    have hnd : ¬ 2 ∣ m - i := by obtain ⟨r, rfl⟩ := he; omega
    rw [padicValNat.eq_zero_of_not_dvd hnd]
    exact Nat.zero_le _
  · -- `i` odd: G4 with `n = 4m`, `i₀ = i`, `e = v₂(m - i)`, then the weight at `l = 4i`
    have hvi : padicValNat 2 i = 0 :=
      padicValNat.eq_zero_of_not_dvd (by obtain ⟨r, rfl⟩ := ho; omega)
    have hdvd : 2 ^ (padicValNat 2 (m - i) + 2) ∣ 4 * m - 4 * i := by
      have e4 : 4 * m - 4 * i = (m - i) * 4 := by omega
      rw [e4, pow_add]
      exact mul_dvd_mul pow_padicValNat_dvd (by norm_num)
    have hk := kummer_label_bound (4 * m) i (padicValNat 2 (m - i)) hi1 (by omega) hdvd
    have hwi := hw (4 * i) (by omega) (by omega)
    have h0 : 4 * i % 2 = 0 := by omega
    omega

end KrawDev

/-!
# EEG. `EG_bound` for `a = v₂ m ≥ 3` from the relaxed odd GC1 (`M = m - 1` shift)

`F_m (k+1) = a + F_M k` with `M = m - 1` odd. The column-count inequality for even `m` is then the odd
inequality for `M` at shifted arguments `(P, J) = (max (p-2) (j-1), j-1)`; the constant `a`
cancels. The relaxed cap `3 i' + 4` comes from `hcapE` (`v₂ (m-i) ≤ 3 i + 1` at `i = i' + 1`).
-/

namespace KrawDev

open Finset

/-- Window model for odd `M` under `P3` and the relaxed cap `3 i + 4`. -/
theorem window_model_rlx (M : ℕ) (hM : M % 2 = 1)
    (hP3 : ∀ i, 1 ≤ i → i < M → padicValNat 2 (M - i) ≤ 4 * i - 2)
    (hcap : ∀ i, 7 ≤ i → i % 2 = 1 → i < M → padicValNat 2 (M - i) ≤ 3 * i + 4)
    (K : ℕ) (hK : K ≤ M) :
    ∃ A e, 1 ≤ e ∧ e ≤ 8 * A + 2 ∧ e ≤ 6 * A + 7 ∧
      (∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2) ∧
      (∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7) ∧
      ∀ k ≤ K, padicValNat 2 (M.descFactorial k) = Fs A e k := by
  suffices hseq : ∃ A e, 1 ≤ e ∧ e ≤ 8 * A + 2 ∧ e ≤ 6 * A + 7 ∧
      (∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2) ∧
      (∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7) ∧
      ∀ i < K, padicValNat 2 (M - i) = aseq A e i by
    obtain ⟨A, e, h1, h2, h3, h4, h5, h6⟩ := hseq
    refine ⟨A, e, h1, h2, h3, h4, h5, fun k hk => ?_⟩
    rw [descFactorial_padicVal_sum M k (by omega), Fs]
    exact Finset.sum_congr rfl fun i hi => h6 i (by simp at hi; omega)
  by_cases hK2 : K ≤ 1
  · refine ⟨0, 1, le_refl _, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · intro s hs; omega
    · intro s _ hs; omega
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have h0 : padicValNat 2 M = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
      simp [aseq, h0]
  · have hne : ((Finset.range K).filter (fun i => i % 2 = 1)).Nonempty :=
      ⟨1, by simp; omega⟩
    obtain ⟨is, his, hmax⟩ := Finset.exists_max_image _ (fun i => padicValNat 2 (M - i)) hne
    simp only [Finset.mem_filter, Finset.mem_range] at his
    obtain ⟨A, hA⟩ : ∃ A, is = 2 * A + 1 := ⟨is / 2, by omega⟩
    set e := padicValNat 2 (M - is) with he
    have hm2 : 2 ≤ M := by omega
    have he1 : 1 ≤ e := by
      have h1 := hmax 1 (by simp; omega)
      have : 1 ≤ padicValNat 2 (M - 1) :=
        one_le_padicValNat_of_dvd (by omega) (by omega)
      omega
    have he8 : e ≤ 8 * A + 2 := by
      have := hP3 is (by omega) (by omega)
      omega
    have hmatch : ∀ i < K, padicValNat 2 (M - i) = aseq A e i := by
      intro i hi
      unfold aseq
      split_ifs with h1 h2
      · rw [h1, ← hA]
      · have hle := hmax i (by simp; omega)
        have hd := (dominant_exact M i is (by omega) (by omega) (by omega) hle).1
        rw [hd, ← he]
        simp only [ndist, ← hA]
      · exact padicVal_even_index M i hM (by omega) (by omega)
    have he6 : e ≤ 6 * A + 7 := by
      by_cases hA2 : A ≤ 2
      · omega
      · have := hcap is (by omega) (by omega) (by omega)
        omega
    refine ⟨A, e, he1, he8, he6, ?_, ?_, hmatch⟩
    · intro s hs
      have h1 := hmatch (2 * s + 1) (by omega)
      rw [aseq_low A e s hs] at h1
      rw [← h1]
      have := hP3 (2 * s + 1) (by omega) (by omega)
      omega
    · intro s hs3 hs
      have h1 := hmatch (2 * s + 1) (by omega)
      rw [aseq_low A e s hs] at h1
      rw [← h1]
      have := hcap (2 * s + 1) (by omega) (by omega) (by omega)
      omega

theorem Fs_zero (A e : ℕ) : Fs A e 0 = 0 := by simp [Fs]

theorem Fs_mono (A e k l : ℕ) (h : k ≤ l) : Fs A e k ≤ Fs A e l := by
  unfold Fs
  exact sum_le_sum_of_subset (range_mono h)

set_option maxHeartbeats 4000000 in
/-- Pure arithmetic of the two-sided reduction (atoms for the `Fs` values). -/
theorem eg_arith_both (p j p' j' c P P' G N4 Fq Fr Fr' Fj Fj' FQ FR FR' : ℕ)
    (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j') (hj1 : 1 ≤ j) (hj'1 : 1 ≤ j')
    (hP : P = max (p - 2) (j - 1)) (hP' : P' = max (p' - 2) (j' - 1))
    (hG1 : P + P' < 4 * G + 4) (hG2 : 4 * G ≤ P + P')
    (hN1 : p + p' < 4 * N4 + 4) (hN2 : 4 * N4 ≤ p + p') (hc : c ≤ N4 + 3)
    (hodd : (j - 1 + (j' - 1) + 1) / 2 + FQ + 1 + FR + FR' + G ≤
      3 * P / 2 + (j - 1) + Fj + (3 * P' / 2 + (j' - 1) + Fj'))
    (m1 : Fr ≤ FR) (m1' : Fr' ≤ FR') (mq : Fq ≤ FQ) :
    (j + j' + 1) / 2 + Fq + Fr + Fr' + c ≤ 3 * p / 2 + 3 * p' / 2 + j + j' + Fj + Fj' := by
  by_cases h1 : j < p <;> by_cases h2 : j' < p'
  · rw [show P = p - 2 by omega, show P' = p' - 2 by omega] at hodd
    (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (j + j') with h2 | h2 <;> omega)
  · rw [show P = p - 2 by omega, show P' = j' - 1 by omega] at hodd
    (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (j + j') with h2 | h2 <;> omega)
  · rw [show P = j - 1 by omega, show P' = p' - 2 by omega] at hodd
    (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (j + j') with h2 | h2 <;> omega)
  · rw [show P = j - 1 by omega, show P' = j' - 1 by omega] at hodd
    (rcases Nat.mod_two_eq_zero_or_one (p) with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (p') with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (j + j') with h2 | h2 <;> omega)

/-- Model form of the column-count inequality (`a` cancelled): needs `c ≤ (p+p')/4 + 3`. -/
theorem EG_model (A e : ℕ) (he1 : 1 ≤ e) (he : e ≤ 8 * A + 2) (he' : e ≤ 6 * A + 7)
    (hP3low : ∀ s, s < A → min (1 + padicValNat 2 (A - s)) e ≤ 8 * s + 2)
    (hcapl : ∀ s, 3 ≤ s → s < A → min (1 + padicValNat 2 (A - s)) e ≤ 6 * s + 7)
    (p j p' j' : ℕ) (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j')
    (hn : 2 ≤ p + p') (c : ℕ) (hc : c ≤ (p + p') / 4 + 3) :
    (j + j' + 1) / 2 + Fs A e ((j + j' + 1) / 2 - 1) + Fs A e ((p + 1) / 2 - 1) +
        Fs A e ((p' + 1) / 2 - 1) + c ≤
      3 * p / 2 + 3 * p' / 2 + j + j' + Fs A e (j - 1) + Fs A e (j' - 1) := by
  wlog hpp : p' ≤ p generalizing p j p' j'
  · have := this p' j' p j hj' hp' hj hp (by omega) (by omega) (by omega)
    rw [show j' + j = j + j' by ring] at this
    omega
  have hp1 : 1 ≤ p := by omega
  have hj1 : 1 ≤ j := by omega
  by_cases hS0 : p' = 0 ∧ p = j
  · obtain ⟨hp0, hpj⟩ := hS0
    have hj'0 : j' = 0 := by omega
    subst hp0; subst hj'0; subst hpj
    by_cases h2 : p = 2
    · subst h2
      norm_num [Fs_zero]
      omega
    · have hodd := Rlx.coupled_margin_relaxed A e he1 he he' hP3low hcapl (p - 2) (p - 2) 0 0
        (by omega) (by omega) (by omega) (by omega) (by omega) ((p - 2) / 4) (by omega)
      have m1 : Fs A e ((p + 1) / 2 - 1) ≤ Fs A e ((p - 2 + 1) / 2) :=
        Fs_mono A e _ _ (by omega)
      have m2 : Fs A e ((p + 0 + 1) / 2 - 1) ≤ Fs A e ((p - 2 + 0 + 1) / 2) :=
        Fs_mono A e _ _ (by omega)
      have m3 : Fs A e (p - 2) ≤ Fs A e (p - 1) := Fs_mono A e _ _ (by omega)
      have h3 : Fs A e ((0 + 1) / 2 - 1) = 0 := by
        rw [show (0 + 1) / 2 - 1 = 0 by omega]; exact Fs_zero A e
      have h4 : Fs A e (0 - 1) = 0 := by
        rw [show 0 - 1 = 0 by omega]; exact Fs_zero A e
      have h5 : Fs A e ((0 + 1) / 2) = 0 := by
        rw [show (0 + 1) / 2 = 0 by omega]; exact Fs_zero A e
      have h6 : Fs A e 0 = 0 := Fs_zero A e
      rw [h5] at hodd
      omega
  · by_cases hp0 : p' = 0
    · -- one side empty, paired: `P = p - 2`, `J = j - 1`
      have hj'0 : j' = 0 := by omega
      subst hp0; subst hj'0
      have hpj : j < p := by omega
      by_cases h2 : p = 2
      · subst h2
        have hj1' : j = 1 := by omega
        subst hj1'
        norm_num [Fs_zero]
        omega
      · have hodd := Rlx.coupled_margin_relaxed A e he1 he he' hP3low hcapl (p - 2) (j - 1) 0 0
          (by omega) (by omega) (by omega) (by omega) (by omega) ((p - 2) / 4) (by omega)
        have m1 : Fs A e ((p + 1) / 2 - 1) ≤ Fs A e ((p - 2 + 1) / 2) :=
          Fs_mono A e _ _ (by omega)
        have m2 : Fs A e ((j + 0 + 1) / 2 - 1) ≤ Fs A e ((j - 1 + 0 + 1) / 2) :=
          Fs_mono A e _ _ (by omega)
        have h3 : Fs A e ((0 + 1) / 2 - 1) = 0 := by
          rw [show (0 + 1) / 2 - 1 = 0 by omega]; exact Fs_zero A e
        have h4 : Fs A e (0 - 1) = 0 := by
          rw [show 0 - 1 = 0 by omega]; exact Fs_zero A e
        have h5 : Fs A e ((0 + 1) / 2) = 0 := by
          rw [show (0 + 1) / 2 = 0 by omega]; exact Fs_zero A e
        rw [h5] at hodd
        omega
    · -- both sides nonempty
      have hj'1 : 1 ≤ j' := by omega
      by_cases hsmall : p ≤ 2 ∧ j = 1 ∧ p' ≤ 2 ∧ j' = 1
      · obtain ⟨h1, h2, h3, h4⟩ := hsmall
        subst h2; subst h4
        interval_cases p <;> interval_cases p' <;> norm_num [Fs_zero] <;> omega
      · obtain ⟨P, hPd⟩ : ∃ P, P = max (p - 2) (j - 1) := ⟨_, rfl⟩
        obtain ⟨P', hP'd⟩ : ∃ P', P' = max (p' - 2) (j' - 1) := ⟨_, rfl⟩
        have hJP : j - 1 ≤ P := by omega
        have hPJ : P ≤ 2 * (j - 1) := by omega
        have hJP' : j' - 1 ≤ P' := by omega
        have hPJ' : P' ≤ 2 * (j' - 1) := by omega
        have hPP : 0 < P + P' := by omega
        have m1 : Fs A e ((p + 1) / 2 - 1) ≤ Fs A e ((P + 1) / 2) := Fs_mono A e _ _ (by omega)
        have m1' : Fs A e ((p' + 1) / 2 - 1) ≤ Fs A e ((P' + 1) / 2) := Fs_mono A e _ _ (by omega)
        have mq : Fs A e ((j + j' + 1) / 2 - 1) ≤ Fs A e ((j - 1 + (j' - 1) + 1) / 2) :=
          Fs_mono A e _ _ (by omega)
        obtain ⟨G, hGd⟩ : ∃ G, G = (P + P') / 4 := ⟨_, rfl⟩
        obtain ⟨N4, hN4d⟩ : ∃ N4, N4 = (p + p') / 4 := ⟨_, rfl⟩
        have hG1 : P + P' < 4 * G + 4 := by omega
        have hG2 : 4 * G ≤ P + P' := by omega
        have hN1 : p + p' < 4 * N4 + 4 := by omega
        have hN2 : 4 * N4 ≤ p + p' := by omega
        have hc' : c ≤ N4 + 3 := by rw [hN4d]; exact hc
        have hodd := Rlx.coupled_margin_relaxed A e he1 he he' hP3low hcapl P (j - 1) P' (j' - 1)
          hJP hPJ hJP' hPJ' hPP G hG2
        exact eg_arith_both p j p' j' c P P' G N4 _ _ _ _ _ _ _ _ hj hp hj' hp' hj1 hj'1 hPd hP'd
          hG1 hG2 hN1 hN2 hc' hodd m1 m1' mq

/-- `⌊log₂ (2n+1)⌋ + 1 ≤ ⌊n/4⌋ + 3` for `n ≥ 2`. -/
theorem log_bound (n : ℕ) (hn : 2 ≤ n) : Nat.log 2 (2 * n + 1) + 1 ≤ n / 4 + 3 := by
  have h1 : 2 ^ Nat.log 2 (2 * n + 1) ≤ 2 * n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hL : 1 ≤ Nat.log 2 (2 * n + 1) := by
    apply Nat.le_log_of_pow_le (by norm_num)
    omega
  obtain ⟨x, hx⟩ : ∃ x, Nat.log 2 (2 * n + 1) = x + 1 := ⟨Nat.log 2 (2 * n + 1) - 1, by omega⟩
  rw [hx, pow_succ] at h1
  have key : ∀ y : ℕ, 4 * y ≤ 2 ^ y + 4 := by
    intro y
    induction y with
    | zero => norm_num
    | succ y ih =>
      rw [pow_succ]
      rcases Nat.lt_or_ge y 3 with h | h
      · interval_cases y <;> norm_num
      · have : 4 ≤ 2 ^ y := by
          calc 4 ≤ 2 ^ 2 := by norm_num
            _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  have := key x
  omega

/-- The shift `F_m (k+1) = v₂ m + F_{m-1} k`. -/
theorem v2_descFactorial_shift (m k : ℕ) (hm1 : 1 ≤ m) (hk : k + 1 ≤ m) :
    padicValNat 2 (m.descFactorial (k + 1)) =
      padicValNat 2 m + padicValNat 2 ((m - 1).descFactorial k) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  rw [Nat.succ_descFactorial_succ, padicValNat.mul (by omega)
    (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)]
  simp

/-- **`EG_bound` for `a ≥ 3`**: the column-count inequality for even `m` with `8 ∣ m`. -/
theorem EG_bound_core (m : ℕ) (hm1 : 1 ≤ m) (hm : m % 2 = 0)
    (ha3 : 3 ≤ padicValNat 2 m)
    (hcapE : ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    (p p' j j' : ℕ) (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j')
    (hn : 2 ≤ p + p') (hjj : 1 ≤ j + j') (hjm : j ≤ m) (hjm' : j' ≤ m) :
    (j + j' + 1) / 2 + padicValNat 2 (m.descFactorial ((j + j' + 1) / 2)) +
        padicValNat 2 (m.descFactorial ((p + 1) / 2)) +
        padicValNat 2 (m.descFactorial ((p' + 1) / 2)) +
        (Nat.log 2 (2 * (p + p') + 1) + 1) ≤
      3 * p / 2 + 3 * p' / 2 + j + padicValNat 2 (m.descFactorial j) +
        j' + padicValNat 2 (m.descFactorial j') + padicValNat 2 m := by
  have h8 : 8 ∣ m := by
    have : 2 ^ 3 ∣ m := (padicValNat_dvd_iff_le (by omega)).2 ha3
    simpa using this
  have hm8 : m % 8 = 0 := by omega
  -- the odd window for `M = m - 1`
  have hM : (m - 1) % 2 = 1 := by omega
  have hP3 : ∀ i, 1 ≤ i → i < m - 1 → padicValNat 2 (m - 1 - i) ≤ 4 * i - 2 := by
    intro i hi1 him
    rcases Nat.even_or_odd i with he | ho
    · have hnd : ¬ 2 ∣ m - 1 - i := by obtain ⟨r, rfl⟩ := he; omega
      rw [padicValNat.eq_zero_of_not_dvd hnd]; omega
    · by_cases h7 : 7 ≤ i
      · have := hcapE (i + 1) (by omega) (by obtain ⟨r, rfl⟩ := ho; omega) (by omega)
        rw [show m - 1 - i = m - (i + 1) by omega]; omega
      · have hi' : i = 1 ∨ i = 3 ∨ i = 5 := by obtain ⟨r, rfl⟩ := ho; omega
        rw [show m - 1 - i = m - (i + 1) by omega]
        have hne : m - (i + 1) ≠ 0 := by omega
        have hlt : padicValNat 2 (m - (i + 1)) < 3 := by
          by_contra hcon
          have h8' : 2 ^ 3 ∣ m - (i + 1) := (padicValNat_dvd_iff_le hne).2 (by omega)
          have h8'' : 8 ∣ m - (i + 1) := by simpa using h8'
          rcases hi' with rfl | rfl | rfl <;> omega
        rcases hi' with rfl | rfl | rfl
        · by_contra hcon
          have h4 : 2 ^ 2 ∣ m - (1 + 1) := (padicValNat_dvd_iff_le hne).2 (by omega)
          have h4' : 4 ∣ m - (1 + 1) := by simpa using h4
          omega
        · omega
        · by_contra hcon
          have h4 : 2 ^ 2 ∣ m - (5 + 1) := (padicValNat_dvd_iff_le hne).2 (by omega)
          have h4' : 4 ∣ m - (5 + 1) := by simpa using h4
          omega
  have hcap : ∀ i, 7 ≤ i → i % 2 = 1 → i < m - 1 → padicValNat 2 (m - 1 - i) ≤ 3 * i + 4 := by
    intro i hi7 hio him
    have := hcapE (i + 1) (by omega) (by omega) (by omega)
    rw [show m - 1 - i = m - (i + 1) by omega]; omega
  obtain ⟨A, e, he1, he, he', hP3low, hcapl, hF⟩ :=
    window_model_rlx (m - 1) hM hP3 hcap (max j j' - 1) (by omega)
  -- `F` values
  have hFx : ∀ x, 1 ≤ x → x ≤ max j j' →
      padicValNat 2 (m.descFactorial x) = padicValNat 2 m + Fs A e (x - 1) := by
    intro x hx1 hx2
    obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
    rw [v2_descFactorial_shift m k hm1 (by omega), hF k (by omega)]
    simp
  have hmod := EG_model A e he1 he he' hP3low hcapl p j p' j' hj hp hj' hp' hn
    (Nat.log 2 (2 * (p + p') + 1) + 1) (log_bound (p + p') hn)
  have hF0 : padicValNat 2 (m.descFactorial 0) = 0 := by simp
  have hFs0 : Fs A e (0 - 1) = 0 := by rw [show 0 - 1 = 0 by omega]; exact Fs_zero A e
  have hq := hFx ((j + j' + 1) / 2) (by omega) (by omega)
  by_cases hp0 : p = 0
  · have hj0 : j = 0 := by omega
    have e1 : (p + 1) / 2 = 0 := by omega
    subst hj0
    have hr' := hFx ((p' + 1) / 2) (by omega) (by omega)
    have hj'x := hFx j' (by omega) (by omega)
    rw [e1] at hmod ⊢
    omega
  · by_cases hp'0 : p' = 0
    · have hj'0 : j' = 0 := by omega
      have e1 : (p' + 1) / 2 = 0 := by omega
      subst hj'0
      have hr := hFx ((p + 1) / 2) (by omega) (by omega)
      have hjx := hFx j (by omega) (by omega)
      rw [e1] at hmod ⊢
      omega
    · have hr := hFx ((p + 1) / 2) (by omega) (by omega)
      have hr' := hFx ((p' + 1) / 2) (by omega) (by omega)
      have hjx := hFx j (by omega) (by omega)
      have hj'x := hFx j' (by omega) (by omega)
      omega

end KrawDev

/-!
# EQ. The `Q` lemma for the even family

`Q_lemma`: `G + τ + c ≥ 2n + 1 + a` where `a = v₂ m`, `G = ∑ gK`, `τ = tauCL (2m) lo K` and
`c = if a ≤ 2 then 3 else log₂ (2n+1) + 1`.  `EG_bound` (the column-count inequality) is proved in
`EvenEG.lean` (`EG_bound_core`).
-/

namespace KrawDev

open Finset

lemma v2_le_of_sub (u w δ : ℕ) (hδ : δ ≠ 0)
    (h : u = w + δ ∨ w = u + δ) (hv : padicValNat 2 u ≤ padicValNat 2 w) :
    padicValNat 2 u ≤ padicValNat 2 δ := by
  have hdu : 2 ^ padicValNat 2 u ∣ u := pow_padicValNat_dvd
  have hdw : 2 ^ padicValNat 2 u ∣ w := (pow_dvd_pow 2 hv).trans pow_padicValNat_dvd
  have : 2 ^ padicValNat 2 u ∣ δ := by
    obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ padicValNat 2 u := ⟨_, rfl⟩
    rw [← hq] at hdu hdw ⊢
    rcases h with h | h
    · rw [h] at hdu; exact (Nat.dvd_add_right hdw).1 hdu
    · rw [h] at hdw; exact (Nat.dvd_add_right hdu).1 hdw
  exact (padicValNat_dvd_iff_le hδ).1 this

lemma v2_sub_eq (M j : ℕ) (hj0 : j ≠ 0) (hjM : j < M) (hv : padicValNat 2 j < padicValNat 2 M) :
    padicValNat 2 (M - j) = padicValNat 2 j := by
  have hM0 : M ≠ 0 := by omega
  have hMj : M - j ≠ 0 := by omega
  have h1 : 2 ^ padicValNat 2 j ∣ M - j :=
    Nat.dvd_sub ((pow_dvd_pow 2 hv.le).trans pow_padicValNat_dvd) pow_padicValNat_dvd
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have h2 : 2 ^ (padicValNat 2 j + 1) ∣ M - j := (padicValNat_dvd_iff_le hMj).2 hlt
    have h3 : 2 ^ (padicValNat 2 j + 1) ∣ M := (padicValNat_dvd_iff_le hM0).2 hv
    have h4 : 2 ^ (padicValNat 2 j + 1) ∣ j := by
      have : M = (M - j) + j := by omega
      rw [this] at h3
      exact (Nat.dvd_add_right h2).1 h3
    have := (padicValNat_dvd_iff_le hj0).1 h4
    omega
  · exact (padicValNat_dvd_iff_le hMj).1 h1

lemma v2_prod_range (f : ℕ → ℕ) (x : ℕ) (hf : ∀ i < x, f i ≠ 0) :
    padicValNat 2 (∏ i ∈ range x, f i) = ∑ i ∈ range x, padicValNat 2 (f i) := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h1 : ∏ i ∈ range x, f i ≠ 0 := prod_ne_zero_iff.2 fun i hi => hf i (by simp at hi; omega)
    rw [prod_range_succ, sum_range_succ, padicValNat.mul h1 (hf x (by omega)),
      ih (fun i hi => hf i (by omega))]

/-- `v₂ C(N,x) + v₂ x! = ∑_{t<x} v₂ (N - t)`. -/
lemma v2_choose_add_fact (N x : ℕ) (hx : x ≤ N) :
    padicValNat 2 (N.choose x) + padicValNat 2 x.factorial =
      ∑ t ∈ range x, padicValNat 2 (N - t) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose N x
  rw [Nat.descFactorial_eq_prod_range] at h
  have hc : N.choose x ≠ 0 := (Nat.choose_pos hx).ne'
  have h2 := congrArg (padicValNat 2) h
  rw [padicValNat.mul (Nat.factorial_ne_zero _) hc,
    v2_prod_range _ x (fun t ht => by omega)] at h2
  omega


lemma v2_le_of_dvd' (a b : ℕ) (hb : b ≠ 0) (h : a ∣ b) : padicValNat 2 a ≤ padicValNat 2 b :=
  (padicValNat_dvd_iff_le hb).1 (pow_padicValNat_dvd.trans h)

lemma v2_lt_of_lt_pow (j b : ℕ) (hj : j ≠ 0) (h : j < 2 ^ b) : padicValNat 2 j < b := by
  by_contra hc
  push Not at hc
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) ((padicValNat_dvd_iff_le hj).2 hc)
  omega

lemma v2_fact_eq (x : ℕ) :
    padicValNat 2 x.factorial = ∑ t ∈ range x, padicValNat 2 (t + 1) := by
  rw [← prod_range_add_one_eq_factorial, v2_prod_range _ x (fun i _ => by omega)]

/-- (i) `v₂ C(m-1,x) = 0` for `x < 2^b ∣ m`. -/
lemma v2_choose_eq_zero (m b x : ℕ) (hm1 : 1 ≤ m) (hb : 2 ^ b ∣ m) (hx : x < 2 ^ b) (hxm : x ≤ m - 1) :
    padicValNat 2 ((m - 1).choose x) = 0 := by
  have hL := v2_choose_add_fact (m - 1) x hxm
  have hbv : b ≤ padicValNat 2 m := (padicValNat_dvd_iff_le (by omega)).1 hb
  have : ∑ t ∈ range x, padicValNat 2 (m - 1 - t) = ∑ t ∈ range x, padicValNat 2 (t + 1) := by
    apply sum_congr rfl
    intro t ht
    have ht := mem_range.1 ht
    have e : m - 1 - t = m - (t + 1) := by omega
    rw [e]
    apply v2_sub_eq _ _ (by omega) (by have := Nat.le_of_dvd (by omega) hb; have := Nat.lt_two_pow_self (n := b); omega)
    have := v2_lt_of_lt_pow (t + 1) b (by omega) (by omega)
    omega
  rw [this, ← v2_fact_eq] at hL
  omega

/-- (ii) `v₂ C(m-1,x) ≤ 3x+1`. -/
lemma v2_choose_le_3x (m : ℕ) (hm1 : 1 ≤ m) (hm4 : m % 4 = 0)
    (hcapE : ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    (x : ℕ) (hx1 : 1 ≤ x) (hx : x ≤ m - 1) :
    padicValNat 2 ((m - 1).choose x) ≤ 3 * x + 1 := by
  have hL := v2_choose_add_fact (m - 1) x hx
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image (range x) (fun t => padicValNat 2 (m - 1 - t))
    ⟨0, by simp; omega⟩
  have hdx := mem_range.1 hd
  have hsplit : ∑ t ∈ range x, padicValNat 2 (m - 1 - t) =
      (∑ t ∈ range d, padicValNat 2 (m - 1 - t)) + padicValNat 2 (m - 1 - d) +
        ∑ t ∈ Ico (d + 1) x, padicValNat 2 (m - 1 - t) := by
    rw [← sum_range_add_sum_Ico _ (show d + 1 ≤ x by omega), sum_range_succ]
  have hleft : ∑ t ∈ range d, padicValNat 2 (m - 1 - t) ≤ padicValNat 2 d.factorial := by
    rw [v2_fact_eq, ← sum_range_reflect (fun s => padicValNat 2 (s + 1)) d]
    apply sum_le_sum
    intro t ht
    have ht := mem_range.1 ht
    have e : d - 1 - t + 1 = d - t := by omega
    simp only [e]
    apply v2_le_of_sub _ (m - 1 - d) (d - t) (by omega) (Or.inl (by omega))
    exact hmax t (mem_range.2 (by omega))
  have hright : ∑ t ∈ Ico (d + 1) x, padicValNat 2 (m - 1 - t) ≤
      padicValNat 2 (x - d - 1).factorial := by
    rw [v2_fact_eq, sum_Ico_eq_sum_range]
    have e : x - (d + 1) = x - d - 1 := by omega
    rw [e]
    apply sum_le_sum
    intro k hk
    have hk := mem_range.1 hk
    apply v2_le_of_sub _ (m - 1 - d) (k + 1) (by omega) (Or.inr (by omega))
    exact hmax _ (mem_range.2 (by omega))
  have hfd : padicValNat 2 d.factorial + padicValNat 2 (x - d - 1).factorial ≤
      padicValNat 2 x.factorial := by
    rw [← padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
    apply v2_le_of_dvd' _ _ (Nat.factorial_ne_zero _)
    have h1 := Nat.factorial_mul_factorial_dvd_factorial_add d (x - d - 1)
    have h2 : (d + (x - d - 1)).factorial ∣ x.factorial :=
      Nat.factorial_dvd_factorial (by omega)
    exact h1.trans h2
  have hC : padicValNat 2 ((m - 1).choose x) ≤ padicValNat 2 (m - 1 - d) := by omega
  refine hC.trans ?_
  have e : m - 1 - d = m - (d + 1) := by omega
  rw [e]
  by_cases hodd : (d + 1) % 2 = 1
  · rw [padicValNat.eq_zero_of_not_dvd (by omega)]; omega
  · by_cases h2 : d + 1 = 2
    · have : padicValNat 2 (m - (d + 1)) ≤ 1 := by
        by_contra hc
        push Not at hc
        have := (padicValNat_dvd_iff_le (p := 2) (a := m - (d + 1)) (n := 2) (by omega)).2 hc
        omega
      omega
    · have := hcapE (d + 1) (by omega) (by omega) (by omega)
      omega


lemma gK_ge_two (m : ℕ)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (k : ℕ) (hk : 1 ≤ k) : 2 ≤ gK m k := by
  unfold gK
  by_cases h : k ≤ 4 * m - 1
  · have := hw2 k hk h; omega
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp; omega

lemma lt_two_pow_aux (k : ℕ) (hk : 2 ≤ k) : k + 1 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

lemma lt_two_pow_aux' (x : ℕ) (hx : 8 ≤ x) : 4 * (x + 1) < 2 ^ (x - 2) := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    have : x + 1 - 2 = (x - 2) + 1 := by omega
    rw [this, pow_succ]; omega

lemma log_small (k : ℕ) (hk : 1 ≤ k) : Nat.log 2 (k + 1) + 1 ≤ k + k % 2 := by
  rcases Nat.lt_or_ge k 2 with h | h
  · have : k = 1 := by omega
    subst this
    have : Nat.log 2 2 = 1 := by simpa using Nat.log_pow (b := 2) (by norm_num) 1
    simp [this]
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega) (lt_two_pow_aux k h)
    omega

/-- Per-row gain: `gK ≥ log₂ (k+1) + 1` once `8 ∣ m`. -/
lemma gK_log (m : ℕ) (hm1 : 1 ≤ m) (hm8 : m % 8 = 0)
    (hcapE : ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    (k : ℕ) (hk : 1 ≤ k) : Nat.log 2 (k + 1) + 1 ≤ gK m k := by
  have hs := log_small k hk
  unfold gK
  by_cases h : k ≤ 4 * m - 1
  · have e := v2_choose_four_mul_sub_one m k hm1 h
    rw [e]
    by_cases hk32 : k < 32
    · rw [v2_choose_eq_zero m 3 (k / 4) hm1 (by norm_num; omega) (by omega) (by omega)]
      omega
    · have hv := v2_choose_le_3x m hm1 (by omega) hcapE (k / 4) (by omega) (by omega)
      have h2 := lt_two_pow_aux' (k / 4) (by omega)
      have h3 := Nat.log_lt_of_lt_pow (b := 2) (x := k / 4 - 2) (y := k + 1) (by omega) (by omega)
      omega
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp; omega

/-- (v) `τ ≥ a + 1 - log₂ (K+1)` when `K + 1 ≤ 2m`. -/
lemma tau_lb (m lo K : ℕ) (hm1 : 1 ≤ m) (hlo : lo ≤ K) (hK : K + 1 ≤ 2 * m) :
    padicValNat 2 m + 1 ≤ tauCL (2 * m) lo K + Nat.log 2 (K + 1) := by
  unfold tauCL
  rw [dif_pos hlo]
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_inf' (⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hlo⟩⟩ :
    (Finset.Icc lo K).Nonempty) (fun t => padicValNat 2 ((2 * m).choose (t + 1)))
  rw [he]
  have ht := Finset.mem_Icc.1 ht
  have hid := Nat.add_one_mul_choose_eq (2 * m - 1) t
  have e2 : 2 * m - 1 + 1 = 2 * m := by omega
  rw [e2] at hid
  have hA : (2 * m - 1).choose t ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hB : (2 * m).choose (t + 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hv := congrArg (padicValNat 2) hid
  rw [padicValNat.mul (by omega) hA, padicValNat.mul hB (by omega),
    padicValNat.mul (by norm_num) (by omega)] at hv
  have h2 : padicValNat 2 2 = 1 := by simp
  have h3 := padicValNat_le_nat_log (p := 2) (t + 1)
  have h4 : Nat.log 2 (t + 1) ≤ Nat.log 2 (K + 1) := Nat.log_mono_right (by omega)
  omega


/-- **Q lemma**: `G + τ + c ≥ 2n + 1 + a`, where `a = v₂ m`, `n` = number of labelled rows,
`G = ∑ gK`, `τ = tauCL (2m) lo K` and `c = if a ≤ 2 then 3 else log₂ (2n+1) + 1`. -/
theorem Q_lemma (m : ℕ) (hm1 : 1 ≤ m) (hm : m % 2 = 0)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (hcapE : ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (hs : s.Nonempty) (hf : ∀ i ∈ s, 1 ≤ f i)
    (lo : ℕ) (hlo : ∀ i ∈ s, lo ≤ f i) (hatt : ∃ i ∈ s, lo = f i) :
    2 * s.card + 1 + padicValNat 2 m ≤
      ∑ i ∈ s, gK m (f i) + tauCL (2 * m) lo (∑ i ∈ s, f i) +
        (if padicValNat 2 m ≤ 2 then 3 else Nat.log 2 (2 * s.card + 1) + 1) := by
  have hG2 : 2 * s.card ≤ ∑ i ∈ s, gK m (f i) := by
    have := Finset.card_nsmul_le_sum s (fun i => gK m (f i)) 2
      (fun i hi => gK_ge_two m hw2 _ (hf i hi))
    simpa [mul_comm] using this
  split_ifs with ha
  · omega
  · push Not at ha
    have hm8 : m % 8 = 0 := by
      have h1 : 2 ^ padicValNat 2 m ∣ m := pow_padicValNat_dvd
      have h2 : 2 ^ 3 ∣ 2 ^ padicValNat 2 m := pow_dvd_pow 2 ha
      have := h2.trans h1
      omega
    have hcard : 1 ≤ s.card := Finset.card_pos.2 hs
    obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image s f hs
    have hGl : 2 * s.card + Nat.log 2 (f i0 + 1) ≤ ∑ i ∈ s, gK m (f i) + 1 := by
      rw [← Finset.add_sum_erase s _ hi0]
      have h1 := gK_log m hm1 hm8 hcapE (f i0) (hf i0 hi0)
      have h2 : 2 * (s.erase i0).card ≤ ∑ i ∈ s.erase i0, gK m (f i) := by
        have := Finset.card_nsmul_le_sum (s.erase i0) (fun i => gK m (f i)) 2
          (fun i hi => gK_ge_two m hw2 _ (hf i (Finset.mem_of_mem_erase hi)))
        simpa [mul_comm] using this
      rw [Finset.card_erase_of_mem hi0] at h2
      omega
    have hK : ∑ i ∈ s, f i ≤ s.card * f i0 := by
      have := Finset.sum_le_card_nsmul s f (f i0) hmax
      simpa using this
    obtain ⟨i1, hi1, hl1⟩ := hatt
    have hloK : lo ≤ ∑ i ∈ s, f i := by
      rw [hl1]; exact Finset.single_le_sum (f := f) (fun i _ => Nat.zero_le _) hi1
    set n := s.card with hn
    set B := Nat.log 2 (2 * n + 1) with hB
    set ℓ := Nat.log 2 (f i0 + 1) with hℓ
    have hn2 : n < 2 ^ B := by
      have : 2 * n + 1 < 2 ^ (B + 1) :=
        Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (2 * n + 1)
      rw [pow_succ] at this; omega
    have hk2 : f i0 + 1 < 2 ^ (ℓ + 1) :=
      Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (f i0 + 1)
    have hN : n * (f i0 + 1) < 2 ^ (B + ℓ + 1) := by
      have : n * (f i0 + 1) < 2 ^ B * 2 ^ (ℓ + 1) := Nat.mul_lt_mul'' hn2 hk2
      rw [← pow_add] at this
      have e : B + (ℓ + 1) = B + ℓ + 1 := by omega
      rwa [e] at this
    have hlogN : Nat.log 2 (n * (f i0 + 1)) ≤ B + ℓ := by
      have := Nat.log_lt_of_lt_pow (b := 2) (by positivity) hN
      omega
    have hNK : ∑ i ∈ s, f i + 1 ≤ n * (f i0 + 1) := by
      rw [Nat.mul_succ]; omega
    by_cases hK1 : ∑ i ∈ s, f i + 1 ≤ 2 * m
    · have h1 := tau_lb m lo _ hm1 hloK hK1
      have h2 : Nat.log 2 (∑ i ∈ s, f i + 1) ≤ Nat.log 2 (n * (f i0 + 1)) :=
        Nat.log_mono_right hNK
      omega
    · have h1 : 2 ^ padicValNat 2 m ≤ m :=
        Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have h2 : 2 ^ (padicValNat 2 m + 1) ≤ n * (f i0 + 1) := by
        rw [pow_succ]; omega
      have h3 := Nat.le_log_of_pow_le (b := 2) (by norm_num) h2
      omega


/-- **`E_G` bound** (the column-count inequality; `F k = v₂ (m)_k`, `a = v₂ m`,
`c = if a ≤ 2 then 3 else log₂ (2(p+p')+1) + 1`).  Proved by `EG_bound_core` (EvenEG.lean). -/
theorem EG_bound (m : ℕ) (hm1 : 1 ≤ m) (hm : m % 2 = 0)
    (ha3 : 3 ≤ padicValNat 2 m)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (hcapE : ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    (p p' j j' : ℕ) (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p') (hp' : p' ≤ 2 * j')
    (hn : 2 ≤ p + p') (hjj : 1 ≤ j + j') (hjm : j ≤ m) (hjm' : j' ≤ m) :
    (j + j' + 1) / 2 + padicValNat 2 (m.descFactorial ((j + j' + 1) / 2)) +
        padicValNat 2 (m.descFactorial ((p + 1) / 2)) +
        padicValNat 2 (m.descFactorial ((p' + 1) / 2)) +
        (Nat.log 2 (2 * (p + p') + 1) + 1) ≤
      3 * p / 2 + 3 * p' / 2 + j + padicValNat 2 (m.descFactorial j) +
        j' + padicValNat 2 (m.descFactorial j') + padicValNat 2 m :=
  EG_bound_core m hm1 hm ha3 hcapE p p' j j' hj hp hj' hp' hn hjj hjm hjm'

/-- `Q_lemma` for the two label families `h`, `g`. -/
theorem Q_even (m : ℕ) (hm1 : 1 ≤ m) (hm : m % 2 = 0)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (hcapE : ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    (h g : Fin (2 * m) → ℕ) (hne : (supp h).Nonempty ∨ (supp g).Nonempty)
    (lo : ℕ) (hloh : ∀ i, h i ≠ 0 → lo ≤ h i) (hlog : ∀ i, g i ≠ 0 → lo ≤ g i)
    (hatt : (∃ i, h i ≠ 0 ∧ lo = h i) ∨ (∃ i, g i ≠ 0 ∧ lo = g i)) :
    2 * ((supp h).card + (supp g).card) + 1 + padicValNat 2 m ≤
      ((∑ i ∈ supp h, gK m (h i)) + ∑ i ∈ supp g, gK m (g i)) +
        tauCL (2 * m) lo (∑ i, h i + ∑ i, g i) +
        (if padicValNat 2 m ≤ 2 then 3
          else Nat.log 2 (2 * ((supp h).card + (supp g).card) + 1) + 1) := by
  have key := Q_lemma m hm1 hm hw2 hcapE ((supp h).disjSum (supp g)) (Sum.elim h g)
    (by
      rcases hne with hne | hne
      · obtain ⟨i, hi⟩ := hne; exact ⟨Sum.inl i, by simpa using hi⟩
      · obtain ⟨i, hi⟩ := hne; exact ⟨Sum.inr i, by simpa using hi⟩)
    (by
      intro i hi
      rcases i with i | i
      · have : h i ≠ 0 := by simpa [supp] using hi
        simp only [Sum.elim_inl]; omega
      · have : g i ≠ 0 := by simpa [supp] using hi
        simp only [Sum.elim_inr]; omega)
    lo
    (by
      intro i hi
      rcases i with i | i
      · have : h i ≠ 0 := by simpa [supp] using hi
        exact hloh i this
      · have : g i ≠ 0 := by simpa [supp] using hi
        exact hlog i this)
    (by
      rcases hatt with ⟨i, hi, hl⟩ | ⟨i, hi, hl⟩
      · exact ⟨Sum.inl i, by simpa [supp] using hi, hl⟩
      · exact ⟨Sum.inr i, by simpa [supp] using hi, hl⟩)
  have e1 : ∑ i ∈ (supp h).disjSum (supp g), gK m (Sum.elim h g i) =
      (∑ i ∈ supp h, gK m (h i)) + ∑ i ∈ supp g, gK m (g i) := by
    rw [Finset.sum_disjSum]; simp
  have e2 : ∑ i ∈ (supp h).disjSum (supp g), Sum.elim h g i = ∑ i, h i + ∑ i, g i := by
    rw [Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    unfold supp
    rw [Finset.sum_filter_ne_zero, Finset.sum_filter_ne_zero]
  rw [e1, e2, Finset.card_disjSum] at key
  exact key

end KrawDev

/-!
# ES. The single-row case (C2) of the even margin

For every `m ≥ 1` and label `k ≥ 1` with the (weak) row weight bound `v₂ C(4m-1, k) ≤ k + k % 2`:
`v₂ m + 2 ≤ gK m k + v₂ C(2m, k+1)`, i.e. one row pays its own `τ`-loss `a = v₂ m` (`C2`).
Paper: `C(N,y)C(y,x) = C(N,x)C(N-x,y-x)` with `N = m-1`, `y = ⌊k/2⌋`, `x = ⌊k/4⌋`.
-/

namespace KrawDev

private lemma ds2' (x : ℕ) : (Nat.digits 2 x).sum = x % 2 + (Nat.digits 2 (x / 2)).sum := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [Nat.digits_def' (by norm_num) hx]; simp

private lemma kummer2' (N k : ℕ) (hk : k ≤ N) :
    padicValNat 2 (N.choose k) =
      (Nat.digits 2 k).sum + (Nat.digits 2 (N - k)).sum - (Nat.digits 2 N).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (k := k) (n := N - k)
  rw [Nat.sub_add_cancel hk] at h
  simpa using h

/-- `v₂ C(2m-1, k) = v₂ C(m-1, ⌊k/2⌋)` for `k ≤ 2m - 1`. -/
theorem v2_choose_two_mul_sub_one (m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ 2 * m - 1) :
    padicValNat 2 ((2 * m - 1).choose k) = padicValNat 2 ((m - 1).choose (k / 2)) := by
  have hq : k / 2 ≤ m - 1 := by omega
  rw [kummer2' _ _ hk, kummer2' _ _ hq]
  have e1 := ds2' k
  have e2 := ds2' (2 * m - 1 - k)
  have e3 := ds2' (2 * m - 1)
  have f1 : (2 * m - 1 - k) / 2 = m - 1 - k / 2 := by omega
  have f2 : (2 * m - 1) / 2 = m - 1 := by omega
  rw [f1] at e2
  rw [f2] at e3
  have g1 : (2 * m - 1) % 2 = 1 := by omega
  have g2 : (2 * m - 1 - k) % 2 + k % 2 = 1 := by omega
  omega

/-- `v₂ C(n, j) ≤ n`. -/
theorem v2_choose_le (n j : ℕ) : padicValNat 2 (n.choose j) ≤ n := by
  have hpos : n.choose j ≠ 0 ∨ n < j := by
    by_cases h : j ≤ n
    · left; exact (Nat.choose_pos h).ne'
    · right; omega
  rcases hpos with h | h
  · have hd : 2 ^ padicValNat 2 (n.choose j) ∣ n.choose j := pow_padicValNat_dvd
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
    have h2 := Nat.choose_le_two_pow n j
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (this.trans h2)
  · rw [Nat.choose_eq_zero_of_lt h]; simp

theorem two_mul_le_two_pow (v : ℕ) (hv : 1 ≤ v) : 2 * v ≤ 2 ^ v := by
  induction v, hv using Nat.le_induction with
  | base => norm_num
  | succ v hv ih => rw [pow_succ]; omega

/-- **C2** The single-row bound. -/
theorem single_row_gain (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hwt : k ≤ 4 * m - 1 → padicValNat 2 ((4 * m - 1).choose k) ≤ k + k % 2) :
    padicValNat 2 m + 2 ≤ gK m k + padicValNat 2 ((2 * m).choose (k + 1)) := by
  by_cases hk2 : k ≤ 2 * m - 1
  · have hk4 : k ≤ 4 * m - 1 := by omega
    have hw := hwt hk4
    have hx := v2_choose_four_mul_sub_one m k hm hk4
    have hy := v2_choose_two_mul_sub_one m k hm hk2
    -- C(2m, k+1) (k+1) = 2m C(2m-1, k)
    have hid := Nat.add_one_mul_choose_eq (2 * m - 1) k
    rw [show 2 * m - 1 + 1 = 2 * m by omega] at hid
    have hC1 : (2 * m - 1).choose k ≠ 0 := (Nat.choose_pos hk2).ne'
    have hC2 : (2 * m).choose (k + 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hv := congrArg (padicValNat 2) hid
    rw [padicValNat.mul (by omega) hC1, padicValNat.mul hC2 (by omega)] at hv
    have h2m : padicValNat 2 (2 * m) = padicValNat 2 m + 1 := by
      rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]; ring
    -- Pascal-type identity relating C(N,y), C(y,x), C(N,x)
    have hxy : k / 4 ≤ k / 2 := by omega
    have hyN : k / 2 ≤ m - 1 := by omega
    have hcm := Nat.choose_mul (n := m - 1) (k := k / 2) (s := k / 4) hxy
    have hA : (m - 1).choose (k / 2) ≠ 0 := (Nat.choose_pos hyN).ne'
    have hB : (k / 2).choose (k / 4) ≠ 0 := (Nat.choose_pos hxy).ne'
    have hC : (m - 1).choose (k / 4) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hD : (m - 1 - k / 4).choose (k / 2 - k / 4) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hvv := congrArg (padicValNat 2) hcm
    rw [padicValNat.mul hA hB, padicValNat.mul hC hD] at hvv
    have hyb := v2_choose_le (k / 2) (k / 4)
    -- `v₂ (k+1)` bounds
    have hkk : padicValNat 2 (k + 1) ≤ (k + 1) / 2 ∨ k % 2 = 0 := by
      by_cases hodd : k % 2 = 0
      · right; exact hodd
      · left
        by_cases hv0 : padicValNat 2 (k + 1) = 0
        · omega
        · have h1 : 2 ^ padicValNat 2 (k + 1) ≤ k + 1 :=
            Nat.le_of_dvd (by omega) pow_padicValNat_dvd
          have h2 := two_mul_le_two_pow _ (Nat.one_le_iff_ne_zero.2 hv0)
          omega
    have hk0 : k % 2 = 0 → padicValNat 2 (k + 1) = 0 := fun h =>
      padicValNat.eq_zero_of_not_dvd (by omega)
    unfold gK
    omega
  · -- `k ≥ 2m`: the central binomial vanishes, `gK` is large
    push_neg at hk2
    rw [Nat.choose_eq_zero_of_lt (by omega : 2 * m < k + 1), padicValNat.zero, add_zero]
    unfold gK
    have ha : padicValNat 2 m + 1 ≤ m := by
      have h1 : 2 ^ padicValNat 2 m ≤ m := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have := Nat.lt_two_pow_self (n := padicValNat 2 m)
      omega
    by_cases hk4 : k ≤ 4 * m - 1
    · have hx := v2_choose_four_mul_sub_one m k hm hk4
      have hb := v2_choose_le (m - 1) (k / 4)
      omega
    · rw [Nat.choose_eq_zero_of_lt (by omega : 4 * m - 1 < k), padicValNat.zero]
      omega

theorem tauCL_self (M k : ℕ) : tauCL M k k = padicValNat 2 (M.choose (k + 1)) := by
  unfold tauCL
  rw [dif_pos le_rfl]
  simp

/-- Helper: sums over a label function with a single nonzero entry. -/
private theorem sum_eq_of_supp_singleton {m : ℕ} (h : Fin (2 * m) → ℕ) (i0 : Fin (2 * m))
    (hs : supp h = {i0}) : ∑ i, h i = h i0 := by
  rw [← Finset.sum_filter_ne_zero]
  have : (Finset.univ.filter fun i => h i ≠ 0) = supp h := rfl
  rw [this, hs, Finset.sum_singleton]

private theorem sum_eq_zero_of_supp_empty {m : ℕ} (h : Fin (2 * m) → ℕ) (hs : supp h = ∅) :
    ∑ i, h i = 0 := by
  rw [← Finset.sum_filter_ne_zero]
  have : (Finset.univ.filter fun i => h i ≠ 0) = supp h := rfl
  rw [this, hs, Finset.sum_empty]

/-- The core inequality for a single labelled row, from `single_row_gain` (the `h`-side case). -/
private theorem core_single_h (m : ℕ) (hm1 : 1 ≤ m)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (h g : Fin (2 * m) → ℕ) (hs : (supp h).card = 1) (hg : supp g = ∅)
    (j j' : ℕ) (hj : j ≤ (supp h).card) (hp : (supp h).card ≤ 2 * j)
    (hj' : j' ≤ (supp g).card) (lo : ℕ) (hloh : ∀ i, h i ≠ 0 → lo ≤ h i)
    (hatt : ∃ i, h i ≠ 0 ∧ lo = h i) :
    (j + j' + 1) / 2 + padicValNat 2 (m.descFactorial ((j + j' + 1) / 2)) + 1 +
        padicValNat 2 (m.descFactorial (((supp h).card + 1) / 2)) +
        padicValNat 2 (m.descFactorial (((supp g).card + 1) / 2)) +
        2 * ((supp h).card + (supp g).card) ≤
      3 * (supp h).card / 2 + 3 * (supp g).card / 2 + j + padicValNat 2 (m.descFactorial j) +
        j' + padicValNat 2 (m.descFactorial j') +
        ((∑ i ∈ supp h, gK m (h i)) + ∑ i ∈ supp g, gK m (g i)) +
        tauCL (2 * m) lo (∑ i, h i + ∑ i, g i) := by
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.1 hs
  have hmem : i0 ∈ supp h := by rw [hi0]; simp
  have hk : h i0 ≠ 0 := by
    have := hmem; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hlo : lo = h i0 := by
    obtain ⟨i, hi, hlo⟩ := hatt
    have : i ∈ supp h := by simp [supp, hi]
    rw [hi0, Finset.mem_singleton] at this
    rw [hlo, this]
  have hcg : (supp g).card = 0 := by rw [hg]; simp
  have hj1 : j = 1 := by omega
  have hj0 : j' = 0 := by omega
  have hsumh := sum_eq_of_supp_singleton h i0 hi0
  have hsumg := sum_eq_zero_of_supp_empty g hg
  have hG : ∑ i ∈ supp h, gK m (h i) = gK m (h i0) := by rw [hi0, Finset.sum_singleton]
  have hG0 : ∑ i ∈ supp g, gK m (g i) = 0 := by rw [hg, Finset.sum_empty]
  have hrow := single_row_gain m (h i0) hm1 (Nat.one_le_iff_ne_zero.2 hk)
    (fun hk' => by have := hw2 (h i0) (Nat.one_le_iff_ne_zero.2 hk) hk'; omega)
  rw [hsumh, hsumg, hG, hG0, hlo]
  simp only [add_zero]
  rw [tauCL_self, hs, hcg, hj1, hj0]
  simp only [Nat.descFactorial_one, Nat.descFactorial_zero, padicValNat.one]
  norm_num
  omega

/-- The core inequality for a single labelled row, from `single_row_gain` (the `g`-side case). -/
private theorem core_single_g (m : ℕ) (hm1 : 1 ≤ m)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (h g : Fin (2 * m) → ℕ) (hs : (supp g).card = 1) (hg : supp h = ∅)
    (j j' : ℕ) (hj : j ≤ (supp h).card)
    (hj' : j' ≤ (supp g).card) (hp' : (supp g).card ≤ 2 * j') (lo : ℕ) (hlog : ∀ i, g i ≠ 0 → lo ≤ g i)
    (hatt : ∃ i, g i ≠ 0 ∧ lo = g i) :
    (j + j' + 1) / 2 + padicValNat 2 (m.descFactorial ((j + j' + 1) / 2)) + 1 +
        padicValNat 2 (m.descFactorial (((supp h).card + 1) / 2)) +
        padicValNat 2 (m.descFactorial (((supp g).card + 1) / 2)) +
        2 * ((supp h).card + (supp g).card) ≤
      3 * (supp h).card / 2 + 3 * (supp g).card / 2 + j + padicValNat 2 (m.descFactorial j) +
        j' + padicValNat 2 (m.descFactorial j') +
        ((∑ i ∈ supp h, gK m (h i)) + ∑ i ∈ supp g, gK m (g i)) +
        tauCL (2 * m) lo (∑ i, h i + ∑ i, g i) := by
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.1 hs
  have hmem : i0 ∈ supp g := by rw [hi0]; simp
  have hk : g i0 ≠ 0 := by
    have := hmem; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hlo : lo = g i0 := by
    obtain ⟨i, hi, hlo⟩ := hatt
    have : i ∈ supp g := by simp [supp, hi]
    rw [hi0, Finset.mem_singleton] at this
    rw [hlo, this]
  have hch : (supp h).card = 0 := by rw [hg]; simp
  have hj0 : j = 0 := by omega
  have hj1 : j' = 1 := by omega
  have hsumg := sum_eq_of_supp_singleton g i0 hi0
  have hsumh := sum_eq_zero_of_supp_empty h hg
  have hG : ∑ i ∈ supp g, gK m (g i) = gK m (g i0) := by rw [hi0, Finset.sum_singleton]
  have hG0 : ∑ i ∈ supp h, gK m (h i) = 0 := by rw [hg, Finset.sum_empty]
  have hrow := single_row_gain m (g i0) hm1 (Nat.one_le_iff_ne_zero.2 hk)
    (fun hk' => by have := hw2 (g i0) (Nat.one_le_iff_ne_zero.2 hk) hk'; omega)
  rw [hsumh, hsumg, hG, hG0, hlo]
  simp only [add_zero, zero_add]
  rw [tauCL_self, hs, hch, hj1, hj0]
  simp only [Nat.descFactorial_one, Nat.descFactorial_zero, padicValNat.one]
  norm_num
  omega

/-- The single-labelled-row case of `margin_even_core_lo`. -/
theorem margin_even_core_lo_single (m : ℕ) (hm1 : 1 ≤ m)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (h g : Fin (2 * m) → ℕ) (hn : (supp h).card + (supp g).card = 1)
    (lo : ℕ) (hloh : ∀ i, h i ≠ 0 → lo ≤ h i) (hlog : ∀ i, g i ≠ 0 → lo ≤ g i)
    (hatt : (∃ i, h i ≠ 0 ∧ lo = h i) ∨ (∃ i, g i ≠ 0 ∧ lo = g i))
    (j j' : ℕ) (hj : j ≤ (supp h).card) (hp : (supp h).card ≤ 2 * j)
    (hj' : j' ≤ (supp g).card) (hp' : (supp g).card ≤ 2 * j') :
    (j + j' + 1) / 2 + padicValNat 2 (m.descFactorial ((j + j' + 1) / 2)) + 1 +
        padicValNat 2 (m.descFactorial (((supp h).card + 1) / 2)) +
        padicValNat 2 (m.descFactorial (((supp g).card + 1) / 2)) +
        2 * ((supp h).card + (supp g).card) ≤
      3 * (supp h).card / 2 + 3 * (supp g).card / 2 + j + padicValNat 2 (m.descFactorial j) +
        j' + padicValNat 2 (m.descFactorial j') +
        ((∑ i ∈ supp h, gK m (h i)) + ∑ i ∈ supp g, gK m (g i)) +
        tauCL (2 * m) lo (∑ i, h i + ∑ i, g i) := by
  rcases (by omega : ((supp h).card = 1 ∧ (supp g).card = 0) ∨
      ((supp h).card = 0 ∧ (supp g).card = 1)) with ⟨h1, h0⟩ | ⟨h0, h1⟩
  · have hg : supp g = ∅ := Finset.card_eq_zero.1 h0
    refine core_single_h m hm1 hw2 h g h1 hg j j' hj hp hj' lo hloh ?_
    rcases hatt with hh | hh
    · exact hh
    · obtain ⟨i, hi, _⟩ := hh
      exact absurd (by simp [supp, hi] : i ∈ supp g) (by rw [hg]; simp)
  · have hh : supp h = ∅ := Finset.card_eq_zero.1 h0
    refine core_single_g m hm1 hw2 h g h1 hh j j' hj hj' hp' lo hlog ?_
    rcases hatt with hh' | hh'
    · obtain ⟨i, hi, _⟩ := hh'
      exact absurd (by simp [supp, hi] : i ∈ supp h) (by rw [hh]; simp)
    · exact hh'

end KrawDev

/-!
# EM. The arithmetic of the even family

`margin_even_core_lo` is the pure inequality (in `F k = v₂ (m)_k`) to which `harith` reduces, using
`(2m-p)!·(2m)_p = (2m)!`, G1 (`v₂ (2m)_p = ⌈p/2⌉ + F ⌈p/2⌉`), G2
(`C(2m-j-j', m-j)(2m)_{j+j'} = C(2m,m)(m)_j(m)_{j'}`) and `v₂ C(2m,m) = s2 m`.
Then `permanent_ne_zero_even_of_core_lo`: the last piece is `EG_bound` (in `EvenQ.lean`, proved in `EvenEG.lean`), used by `margin_even_core_lo_multi` (two or more labelled rows;
the single-row case is `margin_even_core_lo_single` in `EvenSingle.lean`).
-/

namespace KrawDev

open Finset

private lemma descF_ne_em (n k : ℕ) (h : k ≤ n) : n.descFactorial k ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

/-- **Core**: with `F k = v₂ (m.descFactorial k)`, `r = ⌈p/2⌉`, `r' = ⌈p'/2⌉`, `q = ⌈(j+j')/2⌉`,
`G = ∑ gK` over the labelled rows and `τ = tauCL (2m) lo (∑ h + ∑ g)`:
`q + F q + 1 + F r + F r' + 2(p + p') ≤ ⌊3p/2⌋ + ⌊3p'/2⌋ + j + F j + j' + F j' + G + τ`,
i.e. `E_col + ∑(gK - 2) + τ ≥ 1` (`E_col = ⌊3p/2⌋ + j + F j + ⌊3p'/2⌋ + j' + F j' - q - F q - F r - F r'`,
`G - 2(p+p') = ∑ (gK - 2)`). -/
theorem margin_even_core_lo_multi (m : ℕ) (hm1 : 1 ≤ m) (hm : m % 2 = 0)
    (ha3 : 3 ≤ padicValNat 2 m)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (hcapE : ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    (h g : Fin (2 * m) → ℕ) (hne : (supp h).Nonempty ∨ (supp g).Nonempty)
    (lo : ℕ) (hlo1 : 1 ≤ lo) (hloh : ∀ i, h i ≠ 0 → lo ≤ h i) (hlog : ∀ i, g i ≠ 0 → lo ≤ g i)
    (hatt : (∃ i, h i ≠ 0 ∧ lo = h i) ∨ (∃ i, g i ≠ 0 ∧ lo = g i))
    (hn : 2 ≤ (supp h).card + (supp g).card)
    (j j' : ℕ) (hj : j ≤ (supp h).card) (hp : (supp h).card ≤ 2 * j)
    (hj' : j' ≤ (supp g).card) (hp' : (supp g).card ≤ 2 * j')
    (hjj : 1 ≤ j + j') (hjm : j ≤ m) (hjm' : j' ≤ m) :
    (j + j' + 1) / 2 + padicValNat 2 (m.descFactorial ((j + j' + 1) / 2)) + 1 +
        padicValNat 2 (m.descFactorial (((supp h).card + 1) / 2)) +
        padicValNat 2 (m.descFactorial (((supp g).card + 1) / 2)) +
        2 * ((supp h).card + (supp g).card) ≤
      3 * (supp h).card / 2 + 3 * (supp g).card / 2 + j + padicValNat 2 (m.descFactorial j) +
        j' + padicValNat 2 (m.descFactorial j') +
        ((∑ i ∈ supp h, gK m (h i)) + ∑ i ∈ supp g, gK m (g i)) +
        tauCL (2 * m) lo (∑ i, h i + ∑ i, g i) := by
  have hQ := Q_even m hm1 hm hw2 hcapE h g hne lo hloh hlog hatt
  have hE := EG_bound m hm1 hm ha3 hw2 hcapE (supp h).card (supp g).card j j' hj hp hj' hp' hn hjj
    hjm hjm'
  rw [if_neg (by omega)] at hQ
  omega

/-- **Core**: with `F k = v₂ (m.descFactorial k)`, `r = ⌈p/2⌉`, `r' = ⌈p'/2⌉`, `q = ⌈(j+j')/2⌉`,
`G = ∑ gK` over the labelled rows and `τ = tauCL (2m) lo (∑ h + ∑ g)`:
`q + F q + 1 + F r + F r' + 2(p + p') ≤ ⌊3p/2⌋ + ⌊3p'/2⌋ + j + F j + j' + F j' + G + τ`,
i.e. `E_col + ∑(gK - 2) + τ ≥ 1` (`E_col = ⌊3p/2⌋ + j + F j + ⌊3p'/2⌋ + j' + F j' - q - F q - F r - F r'`,
`G - 2(p+p') = ∑ (gK - 2)`). -/
theorem margin_even_core_lo (m : ℕ) (hm1 : 1 ≤ m) (hm : m % 2 = 0)
    (ha3 : 3 ≤ padicValNat 2 m)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (hcapE : ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    (h g : Fin (2 * m) → ℕ) (hne : (supp h).Nonempty ∨ (supp g).Nonempty)
    (lo : ℕ) (hlo1 : 1 ≤ lo) (hloh : ∀ i, h i ≠ 0 → lo ≤ h i) (hlog : ∀ i, g i ≠ 0 → lo ≤ g i)
    (hatt : (∃ i, h i ≠ 0 ∧ lo = h i) ∨ (∃ i, g i ≠ 0 ∧ lo = g i))
    (j j' : ℕ) (hj : j ≤ (supp h).card) (hp : (supp h).card ≤ 2 * j)
    (hj' : j' ≤ (supp g).card) (hp' : (supp g).card ≤ 2 * j')
    (hjj : 1 ≤ j + j') (hjm : j ≤ m) (hjm' : j' ≤ m) :
    (j + j' + 1) / 2 + padicValNat 2 (m.descFactorial ((j + j' + 1) / 2)) + 1 +
        padicValNat 2 (m.descFactorial (((supp h).card + 1) / 2)) +
        padicValNat 2 (m.descFactorial (((supp g).card + 1) / 2)) +
        2 * ((supp h).card + (supp g).card) ≤
      3 * (supp h).card / 2 + 3 * (supp g).card / 2 + j + padicValNat 2 (m.descFactorial j) +
        j' + padicValNat 2 (m.descFactorial j') +
        ((∑ i ∈ supp h, gK m (h i)) + ∑ i ∈ supp g, gK m (g i)) +
        tauCL (2 * m) lo (∑ i, h i + ∑ i, g i) := by
  by_cases hn : (supp h).card + (supp g).card = 1
  · exact margin_even_core_lo_single m hm1 hw2 h g hn lo hloh hlog hatt j j' hj hp hj' hp'
  · have hpos : 0 < (supp h).card + (supp g).card := by
      rcases hne with hne | hne
      · have := Finset.card_pos.mpr hne; omega
      · have := Finset.card_pos.mpr hne; omega
    exact margin_even_core_lo_multi m hm1 hm ha3 hw2 hcapE h g hne lo hlo1 hloh hlog hatt (by omega)
      j j' hj hp hj' hp' hjj hjm hjm'

/-- `harith` from the core. -/
theorem harith_of_core_lo (m : ℕ) (hm1 : 1 ≤ m) (hm : m % 2 = 0)
    (ha3 : 3 ≤ padicValNat 2 m)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (hcapE : ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    (h g : Fin (2 * m) → ℕ) (hne : (supp h).Nonempty ∨ (supp g).Nonempty)
    (lo : ℕ) (hlo1 : 1 ≤ lo) (hloh : ∀ i, h i ≠ 0 → lo ≤ h i) (hlog : ∀ i, g i ≠ 0 → lo ≤ g i)
    (hatt : (∃ i, h i ≠ 0 ∧ lo = h i) ∨ (∃ i, g i ≠ 0 ∧ lo = g i))
    (j j' : ℕ) (hj : j ≤ (supp h).card) (hp : (supp h).card ≤ 2 * j)
    (hj' : j' ≤ (supp g).card) (hp' : (supp g).card ≤ 2 * j')
    (hjj : 1 ≤ j + j') (hjm : j ≤ m) (hjm' : j' ≤ m) :
    2 * padicValNat 2 ((2 * m).factorial) + s2 m + 1 ≤
      (∑ i ∈ supp h, gK m (h i)) + (∑ i ∈ supp g, gK m (g i)) + j + j' +
      padicValNat 2 ((2 * m - (supp h).card).factorial) +
      padicValNat 2 ((2 * m - (supp g).card).factorial) +
      padicValNat 2 ((2 * m - j - j').choose (m - j)) + tauCL (2 * m) lo (∑ i, h i + ∑ i, g i) := by
  have hpm : (supp h).card ≤ 2 * m := by simpa using card_le_univ (supp h)
  have hpm' : (supp g).card ≤ 2 * m := by simpa using card_le_univ (supp g)
  have hcore := margin_even_core_lo m hm1 hm ha3 hw2 hcapE h g hne lo hlo1 hloh hlog hatt j j' hj hp hj' hp' hjj hjm hjm'
  have hD := padicValNat_two_mul_descFactorial m (supp h).card hpm
  have hD' := padicValNat_two_mul_descFactorial m (supp g).card hpm'
  have hDJ := padicValNat_two_mul_descFactorial m (j + j') (by omega)
  have hfac : padicValNat 2 (2 * m - (supp h).card).factorial +
      padicValNat 2 ((2 * m).descFactorial (supp h).card) = padicValNat 2 (2 * m).factorial := by
    rw [← padicValNat.mul (Nat.factorial_ne_zero _) (descF_ne_em _ _ hpm),
      Nat.factorial_mul_descFactorial hpm]
  have hfac' : padicValNat 2 (2 * m - (supp g).card).factorial +
      padicValNat 2 ((2 * m).descFactorial (supp g).card) = padicValNat 2 (2 * m).factorial := by
    rw [← padicValNat.mul (Nat.factorial_ne_zero _) (descF_ne_em _ _ hpm'),
      Nat.factorial_mul_descFactorial hpm']
  have hCne : (2 * m - j - j').choose (m - j) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hBne : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hmj : m.descFactorial j ≠ 0 := descF_ne_em _ _ hjm
  have hmj' : m.descFactorial j' ≠ 0 := descF_ne_em _ _ hjm'
  have hG2 := congrArg (padicValNat 2) (choose_mul_descFactorial m j j' hjm hjm')
  rw [padicValNat.mul hCne (descF_ne_em _ _ (by omega)),
    padicValNat.mul (mul_ne_zero hBne hmj) hmj', padicValNat.mul hBne hmj,
    padicValNat_centralBinom] at hG2
  have hl : 3 * (supp h).card / 2 + ((supp h).card + 1) / 2 = 2 * (supp h).card := by omega
  have hl' : 3 * (supp g).card / 2 + ((supp g).card + 1) / 2 = 2 * (supp g).card := by omega
  omega

/-- The even family, (complete: `EG_bound` is proved in `EvenEG.lean`). -/
theorem permanent_ne_zero_even_of_core_lo (m : ℕ) (hm1 : 1 ≤ m) (hm : m % 2 = 0)
    (ha3 : 3 ≤ padicValNat 2 m)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (hcapE : ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    :
    (OMA.S_oeis_a397445.krawtchouk (4 * m)).permanent ≠ 0 :=
  permanent_ne_zero_even_lo m hm1 (fun k hk hk' => by have := hw2 k hk hk'; omega)
    (fun h g lo hlo1 hloh hlog hatt hne j j' hj hp hj' hp' hjj hjm hjm' =>
      harith_of_core_lo m hm1 hm ha3 hw2 hcapE h g hne lo hlo1 hloh hlog hatt j j' hj hp hj' hp' hjj hjm hjm')

end KrawDev

/-!
# Cap for even `m` in `n`-form

`v₂(n - t) ≤ 3t/4 + 3` for `t ≡ 0 (mod 8)`, `16 ≤ t < n` gives `hcapE` (`v₂(m - i) ≤ 3i + 1` for even `i ≥ 4`).
-/

namespace KrawDev

theorem hcapE_of_cap16 (m : ℕ)
    (hc : ∀ t : ℕ, t % 8 = 0 → 16 ≤ t → t < 4 * m → padicValNat 2 (4 * m - t) ≤ 3 * t / 4 + 3) :
    ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1 := by
  intro i hi4 hi him
  have h := hc (4 * i) (by omega) (by omega) (by omega)
  have h4 : padicValNat 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  rw [show 4 * m - 4 * i = 4 * (m - i) by omega, padicValNat.mul (by norm_num) (by omega), h4] at h
  omega

theorem ha3_of_mod32 (m : ℕ) (h : (4 * m) % 32 = 0) (hm : 0 < m) : 3 ≤ padicValNat 2 m := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← padicValNat_dvd_iff_le (by omega)]
  omega

end KrawDev

theorem OMA.solution : OMA.R_oeis_a397445_R1_H1_R1_H2_R1.H1 := by
  intro n hn h32 _ hw hc
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
  exact KrawDev.permanent_ne_zero_even_of_core_lo m (by omega) (by omega) (KrawDev.ha3_of_mod32 m h32 (by omega)) hw (KrawDev.hcapE_of_cap16 m hc)
