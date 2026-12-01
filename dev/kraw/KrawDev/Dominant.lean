import KrawDev.Gen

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
