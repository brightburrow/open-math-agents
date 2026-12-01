import KrawDev.GenMargin
import KrawDev.ColumnExpansion
import KrawDev.ColumnRegroup
import KrawDev.SubsetSum
import KrawDev.Rows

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
