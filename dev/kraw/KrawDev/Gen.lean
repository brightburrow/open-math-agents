import KrawDev.Defs

/-!
# G. Settled lemmas for the general odd-`m` case (n ≡ 12, 20, 28 mod 32)

Paper outline: doc section "Toward n ≡ 12, 20, 28 mod 32". These four facts are settled and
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
