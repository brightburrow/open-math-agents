import OMAReductions.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1_H2_R1

-- Step oeis-a397445.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a397445.R1.H1.R1.H1.R1.H3.R1.H2.R1
-- Credit: @brightburrow

/-!
# KrawDev: shared definitions for the half-matrix 2-adic proof

Target family: `n = 4 * m` with `m = 2 ^ b - 1`, i.e. `n = 2 ^ (b + 2) - 4` (12, 28, 60, ...).
Paper proof: https://claude.ai/artifact/Bq6Ym7mQJx1cbMALNBkR17 (section "Proved on paper").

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

/-!
# WF. When the weight condition fails

For `n ≡ 4 (mod 8)`, `n % 32 ≠ 4`, the weight condition on `μ = n - 1`
(`v₂ C(μ, l) + 2 ≤ l + l % 2` for `1 ≤ l ≤ μ`) fails exactly when `n ≡ t (mod 2^(t+1))` for some
`t ≡ 4 (mod 8)`, `12 ≤ t < n` (matches the scan below `10^7`: `t = 12` or `20` there).
* **WF1** (`⇐`): fails at `l = t`, since `t · C(n-1, t) = (n - t) · C(n-1, t-1)`, `v₂ t = 2`,
  `v₂ (n - t) ≥ t + 1`.
* **WF2** (`⇒`): `v₂ C(μ, l) = ∑_{i<l} v₂ (μ - i) - v₂ (l!)`. Let `i*` maximise `A = v₂ (μ - i*)`;
  by G3 every other term is `≤ v₂ |i - i*|`, so the sum is `≤ A + v₂ (i*!) + v₂ ((l-1-i*)!)
  ≤ A + v₂ ((l-1)!)`, whence `v₂ C(μ, l) ≤ A - v₂ l`. Failure gives `A ≥ l - 1 + l % 2 + v₂ l`,
  and `t = i* + 1` works (parity of `n` rules out `A ≤ 2`, `n % 32 ≠ 4` rules out `t = 4`).
-/

namespace KrawDev

open Finset

/-- **WF1** (`⇐` of the characterisation). -/
theorem weight_fails_of_dvd (n t : ℕ) (ht8 : t % 8 = 4) (htn : t < n)
    (hd : 2 ^ (t + 1) ∣ n - t) :
    ¬ ∀ l : ℕ, 1 ≤ l → l ≤ n - 1 → padicValNat 2 ((n - 1).choose l) + 2 ≤ l + l % 2 := by
  intro hw
  have hwt := hw t (by omega) (by omega)
  have hk : t = (t - 1) + 1 := by omega
  have hid := Nat.choose_succ_right_eq (n - 1) (t - 1)
  rw [← hk, show n - 1 - (t - 1) = n - t by omega] at hid
  have hC : (n - 1).choose t ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hC' : (n - 1).choose (t - 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hN : n - t ≠ 0 := by omega
  have hv := congrArg (padicValNat 2) hid
  rw [padicValNat.mul hC (by omega), padicValNat.mul hC' hN] at hv
  have ht2 : padicValNat 2 t = 2 := by
    obtain ⟨k, hk⟩ : ∃ k, t = 2 ^ 2 * (2 * k + 1) := ⟨t / 8, by omega⟩
    rw [hk, padicValNat.mul (by norm_num) (by omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega)]
  have hNv : t + 1 ≤ padicValNat 2 (n - t) := (padicValNat_dvd_iff_le hN).1 hd
  omega

private lemma descF_ne_wf (n k : ℕ) (h : k ≤ n) : n.descFactorial k ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

private lemma v_fact_add_le_wf (r q : ℕ) :
    padicValNat 2 r.factorial + padicValNat 2 q.factorial ≤ padicValNat 2 (r + q).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := r + q) (k := r) (by omega)
  rw [show r + q - r = q by omega] at h
  have hv := congrArg (padicValNat 2) h
  have hc : (r + q).choose r ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [padicValNat.mul (mul_ne_zero hc (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.mul hc (Nat.factorial_ne_zero _)] at hv
  omega

private lemma sum_v_succ_wf (n : ℕ) :
    ∑ j ∈ range n, padicValNat 2 (j + 1) = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    ring

private lemma v_descF_sum_wf (m u : ℕ) (hu : u ≤ m) :
    padicValNat 2 (m.descFactorial u) = ∑ i ∈ range u, padicValNat 2 (m - i) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.descFactorial_succ, padicValNat.mul (by omega) (descF_ne_wf _ _ (by omega)),
      ih (by omega), sum_range_succ]
    ring

/-- **WF2** (`⇒` of the characterisation). -/
theorem dvd_of_weight_fails (n l : ℕ) (h8 : n % 8 = 4) (h32 : n % 32 ≠ 4) (hl1 : 1 ≤ l)
    (hln : l ≤ n - 1) (hf : l + l % 2 < padicValNat 2 ((n - 1).choose l) + 2) :
    ∃ t : ℕ, t % 8 = 4 ∧ 12 ≤ t ∧ t < n ∧ 2 ^ (t + 1) ∣ n - t := by
  -- `v₂ C(μ,l) + v₂ (l!) = ∑_{i<l} v₂ (μ - i)`
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (n - 1) l
  have hCne : (n - 1).choose l ≠ 0 := (Nat.choose_pos hln).ne'
  have hsum := v_descF_sum_wf (n - 1) l hln
  rw [hdesc, padicValNat.mul (Nat.factorial_ne_zero _) hCne] at hsum
  -- the dominant index
  have hne : (range l).Nonempty := ⟨0, mem_range.2 (by omega)⟩
  obtain ⟨is, his, hmax⟩ :=
    exists_max_image (range l) (fun i => padicValNat 2 (n - 1 - i)) hne
  rw [mem_range] at his
  have hsplit : padicValNat 2 (n - 1 - is) +
      ∑ i ∈ (range l).erase is, padicValNat 2 (n - 1 - i) =
      ∑ i ∈ range l, padicValNat 2 (n - 1 - i) :=
    add_sum_erase (range l) (fun i => padicValNat 2 (n - 1 - i)) (mem_range.2 his)
  set d : ℕ → ℕ := fun i => if i < is then padicValNat 2 (is - i) else padicValNat 2 (i - is)
    with hd
  have hrest : ∑ i ∈ (range l).erase is, padicValNat 2 (n - 1 - i) ≤ ∑ i ∈ range l, d i := by
    calc ∑ i ∈ (range l).erase is, padicValNat 2 (n - 1 - i) ≤ ∑ i ∈ (range l).erase is, d i := by
          apply sum_le_sum
          intro i hi
          rw [mem_erase, mem_range] at hi
          have hmi := hmax i (mem_range.2 hi.2)
          simp only [hd]
          split_ifs with hlt
          · have := min_padicValNat_sub_le (n - 1) i is hlt (by omega)
            rw [min_eq_left hmi] at this
            exact this
          · have := min_padicValNat_sub_le (n - 1) is i (by omega) (by omega)
            rw [min_eq_right hmi] at this
            exact this
      _ ≤ ∑ i ∈ range l, d i := sum_le_sum_of_subset (erase_subset _ _)
  have hdsum : ∑ i ∈ range l, d i =
      padicValNat 2 is.factorial + padicValNat 2 (l - 1 - is).factorial := by
    rw [← sum_range_add_sum_Ico _ (show is ≤ l by omega)]
    congr 1
    · rw [← sum_v_succ_wf is, ← sum_range_reflect (fun j => padicValNat 2 (j + 1)) is]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      simp only [hd, if_pos hj]
      congr 1
      omega
    · have hd1 : ∀ k, d (is + k) = padicValNat 2 k := by
        intro k
        simp only [hd, if_neg (show ¬ (is + k < is) by omega), Nat.add_sub_cancel_left]
      rw [sum_Ico_eq_sum_range, show l - is = (l - 1 - is) + 1 by omega, sum_range_succ']
      have hd0 : d is = 0 := by simpa using hd1 0
      simp only [hd1, hd0, add_zero]
      exact sum_v_succ_wf _
  -- `v₂ (l!) ≥ v₂ l + v₂ (is!) + v₂ ((l-1-is)!)`
  have hlf : padicValNat 2 l.factorial = padicValNat 2 l + padicValNat 2 (l - 1).factorial := by
    conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.factorial_succ]
    rw [padicValNat.mul (by omega) (Nat.factorial_ne_zero _), show l - 1 + 1 = l by omega]
  have hadd := v_fact_add_le_wf is (l - 1 - is)
  rw [show is + (l - 1 - is) = l - 1 by omega] at hadd
  -- small facts about `v₂ l`
  have hl2 : l % 2 = 0 → 1 ≤ padicValNat 2 l := fun h =>
    one_le_padicValNat_of_dvd (by omega) (by omega)
  have hl4 : l % 4 = 0 → 2 ≤ padicValNat 2 l := fun h =>
    (padicValNat_dvd_iff_le (by omega)).1 (by norm_num; omega)
  -- the witness `t = is + 1`, with `A = v₂ (n - t)`
  set A := padicValNat 2 (n - 1 - is) with hA
  have hnt : n - 1 - is = n - (is + 1) := by omega
  have hNne : n - (is + 1) ≠ 0 := by omega
  have hdv : ∀ k, k ≤ A → 2 ^ k ∣ n - (is + 1) := fun k hk => by
    rw [← hnt]; exact (pow_dvd_pow 2 hk).trans pow_padicValNat_dvd
  have d1 : 1 ≤ A → 2 ∣ n - (is + 1) := fun h => by simpa using hdv 1 h
  have d2 : 2 ≤ A → 4 ∣ n - (is + 1) := fun h => by simpa using hdv 2 h
  have d3 : 3 ≤ A → 8 ∣ n - (is + 1) := fun h => by simpa using hdv 3 h
  have d5 : 5 ≤ A → 32 ∣ n - (is + 1) := fun h => by simpa using hdv 5 h
  have key : (is + 1) % 8 = 4 ∧ 12 ≤ is + 1 ∧ is + 1 < n ∧ is + 1 + 1 ≤ A := by
    clear_value A d
    omega
  exact ⟨is + 1, key.1, key.2.1, key.2.2.1, hdv _ key.2.2.2⟩

end KrawDev

theorem OMA.solution : OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro n h8 h32 _ hw hnt
  exfalso
  push_neg at hw
  obtain ⟨l, hl1, hln, hf⟩ := hw
  exact hnt (KrawDev.dvd_of_weight_fails n l h8 h32 hl1 hln (by omega))
