import OMAReductions.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

-- Step oeis-a397445.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a397445.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1
-- Credit: @brightburrow

/-!
`per K_n ≠ 0` for `n = 4m`, `m` odd, under the weight condition and the cap `v₂(n - t) ≤ 3t/4 + 3` for
`t ≡ 4 mod 8`, `28 ≤ t < n` (the cap may fail at `t = 20`), by the half-matrix 2-adic regrouping of
`oeis-a397445.R1.H1.R1.H1.R1.H1`, generalised to odd `m`.

Rows: the weight condition gives `2^(v₂ C(4m-1, 2i) + 2)` per labelled row. Columns: with
`F k = v₂ (m)_k`, the exact margin identity reduces every non-leading term to `E ≥ 1` for the prefix sums of
`v₂(m - i)`. On each window the dominant odd index `i*` pins all other valuations, giving an explicit model
`Fm` (capped Legendre sums `Ψc`). The cap `v₂(m - i) ≤ 3i + 1` for odd `i ≥ 7` supplies the slack against a
second spike; a spike at `i ≤ 5` (at most the weight bound) is absorbed by the small-index slack
(`core_low_smallD_pure_s2`, `core_high_lo_big_s2`). The leading all-zero term has valuation exactly `V`.
-/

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
# GF. The general family: `n = 4m`, `m` odd, weight condition ⟹ `per K_n ≠ 0`

Same assembly as `Main.lean`, with the family-specific lemmas replaced:
`Rn_dvd` → `Rn_dvd_gen` (weight hypothesis instead of V1a), `col_bound` → `col_bound_gen`
(G1, G2 and GM1 instead of V2, V3).
-/

namespace KrawDev

open Finset

private lemma two_pow_val_dvd_gen (n : ℕ) : ∃ k : ℤ, (n : ℤ) = 2 ^ padicValNat 2 n * k := by
  obtain ⟨k, hk⟩ := (pow_padicValNat_dvd : 2 ^ padicValNat 2 n ∣ n)
  exact ⟨k, by exact_mod_cast hk⟩

private lemma descF_ne_gen (n k : ℕ) (h : k ≤ n) : n.descFactorial k ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

private lemma img_card_le_gen {m : ℕ} {h : Fin (2 * m) → ℕ} (ψ : (supp h) → Fin (2 * m)) :
    (img ψ).card ≤ (supp h).card := by
  unfold img
  exact card_image_le.trans (by simp)

private lemma supp_card_le_two_img {m : ℕ} {h : Fin (2 * m) → ℕ} (ψ : (supp h) → Fin (2 * m))
    (hψ : ψ ∈ Adm h) : (supp h).card ≤ 2 * (img ψ).card := by
  simp only [Adm, mem_filter, mem_univ, true_and] at hψ
  have hc := card_eq_sum_card_image ψ (univ : Finset (supp h))
  calc (supp h).card = (univ : Finset (supp h)).card := by simp
    _ = ∑ c ∈ univ.image ψ, (univ.filter fun i => ψ i = c).card := hc
    _ ≤ ∑ _c ∈ univ.image ψ, 2 := sum_le_sum fun c _ => hψ c
    _ = 2 * (img ψ).card := by rw [sum_const, smul_eq_mul, mul_comm]; rfl

private theorem lead_sum_gen (m : ℕ) :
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

private lemma padicValNat_prod_eq_gen {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

/-- Weight condition on `μ = 4m - 1`. -/
abbrev Weights (m : ℕ) : Prop :=
  ∀ l, 1 ≤ l → l ≤ 4 * m - 1 → padicValNat 2 ((4 * m - 1).choose l) + 2 ≤ l + l % 2

/-- **GF1** (as R1, with the weight hypothesis). -/
theorem Rn_dvd_gen (m : ℕ) (hw : Weights m) (i k : ℕ) (hi : i < 2 * m) (hk : 1 ≤ k) :
    (2 : ℤ) ^ (padicValNat 2 ((4 * m - 1).choose (2 * i)) + 2) ∣ Rn (4 * m) (2 * i) k := by
  unfold Rn
  split_ifs with hki
  swap
  · exact dvd_zero _
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = 4 * m - 1 := ⟨_, rfl⟩
  rw [← hμdef]
  have h2i : 2 * i ≤ μ := by omega
  have hkμ : k ≤ μ := le_trans hki h2i
  have hcm := Nat.choose_mul (n := μ) (k := 2 * i) (s := k) hki
  have hA : μ.choose (2 * i) ≠ 0 := (Nat.choose_pos h2i).ne'
  have hB : (2 * i).choose k ≠ 0 := (Nat.choose_pos hki).ne'
  have hC : μ.choose k ≠ 0 := (Nat.choose_pos hkμ).ne'
  have hD : (μ - k).choose (2 * i - k) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hv := congrArg (padicValNat 2) hcm
  rw [padicValNat.mul hA hB, padicValNat.mul hC hD] at hv
  have hwk := hw k hk (by omega)
  rw [← hμdef] at hwk
  have hodd : k % 2 ≤ padicValNat 2 ((2 * i).choose k) := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · omega
    · rw [h]; exact one_le_padicValNat_of_dvd hB (two_dvd_choose_even_odd i k h)
  have hle : padicValNat 2 (μ.choose (2 * i)) + 2 ≤
      k + padicValNat 2 ((μ - k).choose (2 * i - k)) := by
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

/-- **GF2** (as R2). -/
theorem prod_Rn_dvd_gen (m : ℕ) (hw : Weights m) (h : Fin (2 * m) → ℕ) :
    (2 : ℤ) ^ ((∑ i : Fin (2 * m), padicValNat 2 ((4 * m - 1).choose (2 * i.val))) +
        2 * (supp h).card) ∣
      ∏ i : Fin (2 * m), Rn (4 * m) (2 * i.val) (h i) := by
  have hcard : (supp h).card = ∑ i : Fin (2 * m), if h i ≠ 0 then 1 else 0 := by
    simp [supp, Finset.card_filter]
  have hexp : (∑ i : Fin (2 * m), padicValNat 2 ((4 * m - 1).choose (2 * i.val))) +
        2 * (supp h).card =
      ∑ i : Fin (2 * m), (padicValNat 2 ((4 * m - 1).choose (2 * i.val)) +
        2 * (if h i ≠ 0 then 1 else 0)) := by
    rw [hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hexp, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  by_cases hi : h i = 0
  · simp only [hi, ne_eq, not_true_eq_false, if_false, mul_zero, add_zero, Rn_zero]
    exact_mod_cast Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
  · simp only [hi, ne_eq, not_false_eq_true, if_true, mul_one]
    exact Rn_dvd_gen m hw i.val (h i) i.isLt (Nat.one_le_iff_ne_zero.mpr hi)

/-- **GF3** (as K): from C1, C2, G1, G2, GM1, GM2. -/
theorem col_bound_gen (m : ℕ) (hm : m % 2 = 1) (hw : Weights m)
    (hcap : ∀ i, 7 ≤ i → i % 2 = 1 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1) (h g : Fin (2 * m) → ℕ)
    (hne : (supp h).Nonempty ∨ (supp g).Nonempty) :
    (2 : ℤ) ^ (2 * padicValNat 2 ((2 * m).factorial) + s2 m + 1) ∣
      (2 : ℤ) ^ (2 * (supp h).card + 2 * (supp g).card) *
        ∑ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
          N S h * N Sᶜ g := by
  set p := (supp h).card with hp
  set p' := (supp g).card with hp'
  have hpm : p ≤ 2 * m := by simpa using card_le_univ (supp h)
  have hpm' : p' ≤ 2 * m := by simpa using card_le_univ (supp g)
  have hrw : ∑ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
      N S h * N Sᶜ g =
      ∑ S ∈ (univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card = m),
        (∑ ψ ∈ (Adm h).filter (fun ψ => img ψ ⊆ S),
          (2 : ℤ) ^ (img ψ).card * ((2 * m - p).factorial : ℤ) * wt h ψ) *
        (∑ φ ∈ (Adm g).filter (fun φ => img φ ⊆ Sᶜ),
          (2 : ℤ) ^ (img φ).card * ((2 * m - p').factorial : ℤ) * wt g φ) := by
    apply sum_congr rfl
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    have hSc : Sᶜ.card = m := by rw [card_compl, Fintype.card_fin]; omega
    rw [N_eq_sum_Adm m S hS h, N_eq_sum_Adm m Sᶜ hSc g]
  rw [hrw, sum_halves_eq (Adm h) (Adm g) (fun ψ => img ψ) (fun φ => img φ)
    (fun ψ => (2 : ℤ) ^ (img ψ).card * ((2 * m - p).factorial : ℤ) * wt h ψ)
    (fun φ => (2 : ℤ) ^ (img φ).card * ((2 * m - p').factorial : ℤ) * wt g φ)]
  rw [mul_sum]
  apply dvd_sum
  intro ψ hψ
  rw [mul_sum]
  apply dvd_sum
  intro φ hφ
  split_ifs with hc
  swap
  · simp
  obtain ⟨_, hjm, hjm'⟩ := hc
  have hjp : (img ψ).card ≤ p := img_card_le_gen ψ
  have hpj : p ≤ 2 * (img ψ).card := supp_card_le_two_img ψ hψ
  have hjp' : (img φ).card ≤ p' := img_card_le_gen φ
  have hpj' : p' ≤ 2 * (img φ).card := supp_card_le_two_img φ hφ
  set j := (img ψ).card with hj
  set j' := (img φ).card with hj'
  -- valuations: (2m - p)! · (2m)_p = (2m)!, G1 for (2m)_p, G2 + V0' for the binomial
  have hD := padicValNat_two_mul_descFactorial m p hpm
  have hD' := padicValNat_two_mul_descFactorial m p' hpm'
  have hDJ := padicValNat_two_mul_descFactorial m (j + j') (by omega)
  have hfac : padicValNat 2 (2 * m - p).factorial + padicValNat 2 ((2 * m).descFactorial p) =
      padicValNat 2 (2 * m).factorial := by
    rw [← padicValNat.mul (Nat.factorial_ne_zero _) (descF_ne_gen _ _ hpm),
      Nat.factorial_mul_descFactorial hpm]
  have hfac' : padicValNat 2 (2 * m - p').factorial + padicValNat 2 ((2 * m).descFactorial p') =
      padicValNat 2 (2 * m).factorial := by
    rw [← padicValNat.mul (Nat.factorial_ne_zero _) (descF_ne_gen _ _ hpm'),
      Nat.factorial_mul_descFactorial hpm']
  have hCne : (2 * m - j - j').choose (m - j) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hBne : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hmj : m.descFactorial j ≠ 0 := descF_ne_gen _ _ hjm
  have hmj' : m.descFactorial j' ≠ 0 := descF_ne_gen _ _ hjm'
  have hG2 := congrArg (padicValNat 2) (choose_mul_descFactorial m j j' hjm hjm')
  rw [padicValNat.mul hCne (descF_ne_gen _ _ (by omega)),
    padicValNat.mul (mul_ne_zero hBne hmj) hmj', padicValNat.mul hBne hmj,
    padicValNat_centralBinom] at hG2
  have hpos : 0 < p + p' := by
    rcases hne with hne | hne
    · have := card_pos.mpr hne; omega
    · have := card_pos.mpr hne; omega
  have hGM := margin_gen m hm (p3_of_weights m hm hw) hcap p j p' j' hjp hpj hjp' hpj' hjm hjm' hpos
  obtain ⟨k1, hk1⟩ := two_pow_val_dvd_gen (2 * m - p).factorial
  obtain ⟨k2, hk2⟩ := two_pow_val_dvd_gen (2 * m - p').factorial
  obtain ⟨k3, hk3⟩ := two_pow_val_dvd_gen ((2 * m - j - j').choose (m - j))
  rw [hk1, hk2, hk3]
  set e1 := padicValNat 2 (2 * m - p).factorial
  set e2 := padicValNat 2 (2 * m - p').factorial
  set e3 := padicValNat 2 ((2 * m - j - j').choose (m - j))
  have hle : 2 * padicValNat 2 ((2 * m).factorial) + s2 m + 1 ≤
      2 * p + 2 * p' + j + j' + e1 + e2 + e3 := by
    have hl : 3 * p / 2 + (p + 1) / 2 = 2 * p := by omega
    have hl' : 3 * p' / 2 + (p' + 1) / 2 = 2 * p' := by omega
    clear_value p p' j j' e1 e2 e3
    generalize 3 * p / 2 = A at *
    generalize 3 * p' / 2 = A' at *
    generalize (p + 1) / 2 = B at *
    generalize (p' + 1) / 2 = B' at *
    generalize (j + j' + 1) / 2 = C at *
    omega
  have : (2 : ℤ) ^ (2 * p + 2 * p') * ((2 : ℤ) ^ j * (2 ^ e1 * k1) * wt h ψ *
      ((2 : ℤ) ^ j' * (2 ^ e2 * k2) * wt g φ) * (2 ^ e3 * k3)) =
      (2 : ℤ) ^ (2 * p + 2 * p' + j + j' + e1 + e2 + e3) * (k1 * wt h ψ * k2 * wt g φ * k3) := by
    simp only [pow_add]; ring
  rw [this]
  exact Dvd.dvd.mul_right (pow_dvd_pow 2 hle) _

/-- **GF4** The general theorem (assembly as in `Main.permanent_ne_zero_family`). -/
theorem permanent_ne_zero_gen (m : ℕ) (hm : m % 2 = 1) (hw : Weights m)
    (hcap : ∀ i, 7 ≤ i → i % 2 = 1 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1) :
    (OMA.S_oeis_a397445.krawtchouk (4 * m)).permanent ≠ 0 := by
  have hm1 : 1 ≤ m := by omega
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
    obtain ⟨u, hu⟩ := prod_Rn_dvd_gen m hw (fun i => (h i).val)
    obtain ⟨v, hv⟩ := prod_Rn_dvd_gen m hw (fun i => (g i).val)
    obtain ⟨w, hw3⟩ := col_bound_gen m hm hw hcap (fun i => (h i).val) (fun i => (g i).val) hne
    refine ⟨u * v * w, ?_⟩
    have e1 : A h = 2 ^ (vC + 2 * (supp fun i => (h i).val).card) * u := hu
    have e2 : A g = 2 ^ (vC + 2 * (supp fun i => (g i).val).card) * v := hv
    simp only [hT]
    rw [e1, e2]
    have e3 := hw3
    calc (2 : ℤ) ^ (vC + 2 * (supp fun i => (h i).val).card) * u *
          (2 ^ (vC + 2 * (supp fun i => (g i).val).card) * v) *
          ∑ S ∈ F, N S (fun i => (h i).val) * N Sᶜ (fun i => (g i).val)
        = 2 ^ vC * 2 ^ vC * u * v * (2 ^ (2 * (supp fun i => (h i).val).card +
            2 * (supp fun i => (g i).val).card) *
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
    have := lead_sum_gen m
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
      padicValNat_prod_eq_gen _ _ hCne, padicValNat_centralBinom, hV, hvC]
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

/-!
# Cap. The strengthened hypothesis on `n` (P3′)

`Cap n : ∀ t ≡ 4 (mod 8), 12 ≤ t < n → v₂ (n - t) ≤ 3t/4 + 3` (dev/kraw/scans/P3prime.md).
* `weight_of_cap`: Cap implies the weight condition (via WF2: a weight failure gives some `t` with
  `v₂ (n - t) ≥ t + 1 > 3t/4 + 3`).
* `hcap_of_cap`: for `n = 4m`, Cap gives `v₂ (m - i) ≤ 3i + 1` for odd `i ≥ 3` (`t = 4i`).
-/

namespace KrawDev

/-- Cap implies the weight condition. -/
theorem weight_of_cap (n : ℕ) (h8 : n % 8 = 4) (h32 : n % 32 ≠ 4)
    (hc : ∀ t : ℕ, t % 8 = 4 → 12 ≤ t → t < n → padicValNat 2 (n - t) ≤ 3 * t / 4 + 3) :
    ∀ l : ℕ, 1 ≤ l → l ≤ n - 1 → padicValNat 2 ((n - 1).choose l) + 2 ≤ l + l % 2 := by
  intro l hl1 hln
  by_contra hf
  push_neg at hf
  obtain ⟨t, ht8, ht12, htn, hd⟩ := dvd_of_weight_fails n l h8 h32 hl1 hln hf
  have hv := (padicValNat_dvd_iff_le (by omega)).1 hd
  have := hc t ht8 ht12 htn
  omega

/-- Cap on `n = 4m` gives the cap `v₂ (m - i) ≤ 3i + 1` used by `permanent_ne_zero_gen`. -/
theorem hcap_of_cap (m : ℕ)
    (hc : ∀ t : ℕ, t % 8 = 4 → 12 ≤ t → t < 4 * m → padicValNat 2 (4 * m - t) ≤ 3 * t / 4 + 3) :
    ∀ i, 3 ≤ i → i % 2 = 1 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1 := by
  intro i hi3 hi him
  have h := hc (4 * i) (by omega) (by omega) (by omega)
  have h4 : padicValNat 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  rw [show 4 * m - 4 * i = 4 * (m - i) by omega, padicValNat.mul (by norm_num) (by omega), h4] at h
  omega

/-- Cap for `t ≥ 28` only gives the cap `v₂ (m - i) ≤ 3i + 1` for odd `i ≥ 7` (`hcap7`). -/
theorem hcap7_of_cap28 (m : ℕ)
    (hc : ∀ t : ℕ, t % 8 = 4 → 28 ≤ t → t < 4 * m → padicValNat 2 (4 * m - t) ≤ 3 * t / 4 + 3) :
    ∀ i, 7 ≤ i → i % 2 = 1 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1 := by
  intro i hi7 hi him
  have h := hc (4 * i) (by omega) (by omega) (by omega)
  have h4 : padicValNat 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  rw [show 4 * m - 4 * i = 4 * (m - i) by omega, padicValNat.mul (by norm_num) (by omega), h4] at h
  omega

end KrawDev

theorem OMA.solution : OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n h8 _ _ hw _ hc
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
  exact KrawDev.permanent_ne_zero_gen m (by omega) hw (KrawDev.hcap7_of_cap28 m hc)
