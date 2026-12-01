import KrawDev.Gen

/-!
# GP. Pieces of GM1 (`margin_gen`)

`F k = v₂ (m.descFactorial k)`, `a_i = v₂ (m - i)`; `m` odd, `P3 : a_i ≤ 4i - 2` (`1 ≤ i < m`).
GM1 follows from GP1 (upper bound on `F u`), GP2 (lower bound on a block `F b - F a`) and GP3
(pure arithmetic, main thread).
-/

namespace KrawDev

open Finset

private lemma descF_ne_gp (n k : ℕ) (h : k ≤ n) : n.descFactorial k ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

private lemma descF_add_gp (m a k : ℕ) :
    m.descFactorial (a + k) = (m - a).descFactorial k * m.descFactorial a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.descFactorial_succ, ih, Nat.descFactorial_succ,
      show m - (a + k) = m - a - k by omega]
    ring

private lemma legendre_gp (n : ℕ) : padicValNat 2 n.factorial + s2 n = n := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  have h2 := Nat.digit_sum_le 2 n
  simp only [s2]
  omega

private lemma v_fact_two_mul_gp (q : ℕ) :
    padicValNat 2 (2 * q).factorial = q + padicValNat 2 q.factorial := by
  have h := padicValNat_two_mul_descFactorial q (2 * q) le_rfl
  rw [Nat.descFactorial_self, show (2 * q + 1) / 2 = q by omega, Nat.descFactorial_self] at h
  exact h

private lemma v_fact_two_mul_add_one_gp (q : ℕ) :
    padicValNat 2 (2 * q + 1).factorial = q + padicValNat 2 q.factorial := by
  rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
    padicValNat.eq_zero_of_not_dvd (by omega), v_fact_two_mul_gp]
  ring

private lemma v_fact_add_le_gp (r q : ℕ) :
    padicValNat 2 r.factorial + padicValNat 2 q.factorial ≤ padicValNat 2 (r + q).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := r + q) (k := r) (by omega)
  rw [show r + q - r = q by omega] at h
  have hv := congrArg (padicValNat 2) h
  have hc : (r + q).choose r ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [padicValNat.mul (mul_ne_zero hc (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.mul hc (Nat.factorial_ne_zero _)] at hv
  omega

private lemma sum_v_succ_gp (n : ℕ) :
    ∑ j ∈ range n, padicValNat 2 (j + 1) = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    ring

private lemma v_descF_sum_gp (m u : ℕ) (hu : u ≤ m) :
    padicValNat 2 (m.descFactorial u) = ∑ i ∈ range u, padicValNat 2 (m - i) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.descFactorial_succ, padicValNat.mul (by omega) (descF_ne_gp _ _ (by omega)),
      ih (by omega), sum_range_succ]
    ring

private lemma odd_count_gp (m a : ℕ) (hm : m % 2 = 1) (k : ℕ) (hk : a + k ≤ m) :
    (a + k) / 2 - a / 2 ≤ padicValNat 2 ((m - a).descFactorial k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    rw [Nat.descFactorial_succ, padicValNat.mul (by omega) (descF_ne_gp _ _ (by omega))]
    rcases Nat.mod_two_eq_zero_or_one (a + k) with he | hod
    · omega
    · have h2 : 2 ∣ m - a - k := by omega
      have h1 : 1 ≤ padicValNat 2 (m - a - k) := one_le_padicValNat_of_dvd (by omega) h2
      omega

/-- **GP1** Upper bound on `F u`. With `o = ⌊u/2⌋` (number of odd `i < u`): the dominant index
`i*` is odd (`a_i = 0` for even `i`), `a_{i*} ≤ 4 i* - 2 ≤ 8o - 6`; every other odd `i < u` has
`a_i ≤ v₂ (i - i*)` (G3), and those sum to at most `(o - 1) + v₂ ((o-1)!)`
(the differences are `2t` with `t` running over two blocks of total length `o - 1`). -/
theorem F_upper (m : ℕ) (hm : m % 2 = 1)
    (hP3 : ∀ i, 1 ≤ i → i < m → padicValNat 2 (m - i) ≤ 4 * i - 2)
    (u : ℕ) (hu : u ≤ m) (ho : 1 ≤ u / 2) :
    padicValNat 2 (m.descFactorial u) + 8 + s2 (u / 2 - 1) ≤ 10 * (u / 2) := by
  rw [v_descF_sum_gp m u hu]
  have hne : (range u).Nonempty := ⟨0, mem_range.2 (by omega)⟩
  obtain ⟨is, his, hmax⟩ := exists_max_image (range u) (fun i => padicValNat 2 (m - i)) hne
  rw [mem_range] at his
  have hL := legendre_gp (u / 2 - 1)
  by_cases h0 : padicValNat 2 (m - is) = 0
  · have hz : ∑ i ∈ range u, padicValNat 2 (m - i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := hmax i hi
      omega
    rw [hz]
    omega
  -- the dominant index is odd
  have hodd : is % 2 = 1 := by
    by_contra hev
    exact h0 (padicValNat.eq_zero_of_not_dvd (by omega))
  obtain ⟨r, hr⟩ : ∃ r, is = 2 * r + 1 := ⟨is / 2, by omega⟩
  have hP := hP3 is (by omega) (by omega)
  have hsplit : padicValNat 2 (m - is) + ∑ i ∈ (range u).erase is, padicValNat 2 (m - i) =
      ∑ i ∈ range u, padicValNat 2 (m - i) :=
    add_sum_erase (range u) (fun i => padicValNat 2 (m - i)) (mem_range.2 his)
  set d : ℕ → ℕ := fun i => if i < is then padicValNat 2 (is - i) else padicValNat 2 (i - is)
    with hd
  -- every other index: `a_i ≤ min (a_i, a_is) ≤ v₂ |i - is|` (G3)
  have hrest : ∑ i ∈ (range u).erase is, padicValNat 2 (m - i) ≤ ∑ i ∈ range u, d i := by
    calc ∑ i ∈ (range u).erase is, padicValNat 2 (m - i) ≤ ∑ i ∈ (range u).erase is, d i := by
          apply sum_le_sum
          intro i hi
          rw [mem_erase, mem_range] at hi
          have hmi := hmax i (mem_range.2 hi.2)
          simp only [hd]
          split_ifs with hlt
          · have := min_padicValNat_sub_le m i is hlt (by omega)
            rw [min_eq_left hmi] at this
            exact this
          · have := min_padicValNat_sub_le m is i (by omega) (by omega)
            rw [min_eq_right hmi] at this
            exact this
      _ ≤ ∑ i ∈ range u, d i := sum_le_sum_of_subset (erase_subset _ _)
  -- `∑ v₂ |i - is| = v₂ (is!) + v₂ ((u - 1 - is)!)`
  have hdsum : ∑ i ∈ range u, d i =
      padicValNat 2 is.factorial + padicValNat 2 (u - 1 - is).factorial := by
    rw [← sum_range_add_sum_Ico _ (show is ≤ u by omega)]
    congr 1
    · rw [← sum_v_succ_gp is, ← sum_range_reflect (fun j => padicValNat 2 (j + 1)) is]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      simp only [hd, if_pos hj]
      congr 1
      omega
    · have hd1 : ∀ k, d (is + k) = padicValNat 2 k := by
        intro k
        simp only [hd, if_neg (show ¬ (is + k < is) by omega), Nat.add_sub_cancel_left]
      rw [sum_Ico_eq_sum_range, show u - is = (u - 1 - is) + 1 by omega, sum_range_succ']
      have hd0 : d is = 0 := by simpa using hd1 0
      simp only [hd1, hd0, add_zero]
      exact sum_v_succ_gp _
  obtain ⟨q, hq1, hq2⟩ : ∃ q, (u - 1 - is = 2 * q ∨ u - 1 - is = 2 * q + 1) ∧ r + q = u / 2 - 1 :=
    ⟨u / 2 - 1 - r, by omega, by omega⟩
  have hvq : padicValNat 2 (u - 1 - is).factorial = q + padicValNat 2 q.factorial := by
    rcases hq1 with h | h <;> rw [h]
    · exact v_fact_two_mul_gp q
    · exact v_fact_two_mul_add_one_gp q
  have hvr : padicValNat 2 is.factorial = r + padicValNat 2 r.factorial := by
    rw [hr]; exact v_fact_two_mul_add_one_gp r
  have hadd := v_fact_add_le_gp r q
  rw [hq2] at hadd
  rw [← hsplit]
  omega

/-- **GP2** Lower bound on a block: `m (m-1) ⋯` from index `a` to `b - 1` is a product of `b - a`
consecutive integers (divisible by `(b - a)!`), and each odd index gives an even factor. -/
theorem F_block (m : ℕ) (hm : m % 2 = 1) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m) :
    padicValNat 2 (m.descFactorial a) +
        max (padicValNat 2 ((b - a).factorial)) (b / 2 - a / 2) ≤
      padicValNat 2 (m.descFactorial b) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  rw [descF_add_gp m a k,
    padicValNat.mul (descF_ne_gp _ _ (by omega)) (descF_ne_gp _ _ (by omega)),
    show a + k - a = k by omega]
  have h1 : padicValNat 2 k.factorial ≤ padicValNat 2 ((m - a).descFactorial k) :=
    (padicValNat_dvd_iff_le (descF_ne_gp _ _ (by omega))).1
      (pow_padicValNat_dvd.trans (Nat.factorial_dvd_descFactorial _ _))
  have h2 := odd_count_gp m a hm k hb
  have := max_le h1 h2
  omega

end KrawDev
