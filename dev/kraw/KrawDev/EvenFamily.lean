import KrawDev.Shapes
import KrawDev.RowGain
import KrawDev.ColumnExpansion
import KrawDev.ColumnRegroup
import KrawDev.SubsetSum
import KrawDev.Rows
import KrawDev.Valuations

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
