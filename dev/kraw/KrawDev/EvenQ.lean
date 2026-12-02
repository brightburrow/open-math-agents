import KrawDev.EvenFamily
import KrawDev.RowGain
import KrawDev.DistinctSum
import KrawDev.EvenEG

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
