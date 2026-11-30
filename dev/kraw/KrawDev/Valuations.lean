import KrawDev.Defs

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
