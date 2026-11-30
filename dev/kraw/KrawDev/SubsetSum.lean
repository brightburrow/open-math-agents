import KrawDev.Defs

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
