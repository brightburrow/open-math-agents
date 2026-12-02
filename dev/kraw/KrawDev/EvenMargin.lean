import KrawDev.EvenFamily
import KrawDev.EvenQ
import KrawDev.EvenSingle
import KrawDev.Gen

/-!
# EM. The arithmetic of the even family

`margin_even_core_lo` is the pure inequality (in `F k = v₂ (m)_k`) to which `harith` reduces, using
`(2m-p)!·(2m)_p = (2m)!`, G1 (`v₂ (2m)_p = ⌈p/2⌉ + F ⌈p/2⌉`), G2
(`C(2m-j-j', m-j)(2m)_{j+j'} = C(2m,m)(m)_j(m)_{j'}`) and `v₂ C(2m,m) = s2 m`.
Then `permanent_ne_zero_even_of_core_lo`: the last piece is `EG_bound` (in `EvenQ.lean`, proved in `EvenEG.lean`), used by `margin_even_core_lo_multi` (two or more labelled rows;
the single-row case is `margin_even_core_lo_single` in `EvenSingle.lean`).
-/

namespace KrawDev

open Finset

private lemma descF_ne_em (n k : ℕ) (h : k ≤ n) : n.descFactorial k ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

/-- **Core**: with `F k = v₂ (m.descFactorial k)`, `r = ⌈p/2⌉`, `r' = ⌈p'/2⌉`, `q = ⌈(j+j')/2⌉`,
`G = ∑ gK` over the labelled rows and `τ = tauCL (2m) lo (∑ h + ∑ g)`:
`q + F q + 1 + F r + F r' + 2(p + p') ≤ ⌊3p/2⌋ + ⌊3p'/2⌋ + j + F j + j' + F j' + G + τ`,
i.e. `E_col + ∑(gK - 2) + τ ≥ 1` (`E_col = ⌊3p/2⌋ + j + F j + ⌊3p'/2⌋ + j' + F j' - q - F q - F r - F r'`,
`G - 2(p+p') = ∑ (gK - 2)`). -/
theorem margin_even_core_lo_multi (m : ℕ) (hm1 : 1 ≤ m) (hm : m % 2 = 0)
    (ha3 : 3 ≤ padicValNat 2 m)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (hcapE : ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    (h g : Fin (2 * m) → ℕ) (hne : (supp h).Nonempty ∨ (supp g).Nonempty)
    (lo : ℕ) (hlo1 : 1 ≤ lo) (hloh : ∀ i, h i ≠ 0 → lo ≤ h i) (hlog : ∀ i, g i ≠ 0 → lo ≤ g i)
    (hatt : (∃ i, h i ≠ 0 ∧ lo = h i) ∨ (∃ i, g i ≠ 0 ∧ lo = g i))
    (hn : 2 ≤ (supp h).card + (supp g).card)
    (j j' : ℕ) (hj : j ≤ (supp h).card) (hp : (supp h).card ≤ 2 * j)
    (hj' : j' ≤ (supp g).card) (hp' : (supp g).card ≤ 2 * j')
    (hjj : 1 ≤ j + j') (hjm : j ≤ m) (hjm' : j' ≤ m) :
    (j + j' + 1) / 2 + padicValNat 2 (m.descFactorial ((j + j' + 1) / 2)) + 1 +
        padicValNat 2 (m.descFactorial (((supp h).card + 1) / 2)) +
        padicValNat 2 (m.descFactorial (((supp g).card + 1) / 2)) +
        2 * ((supp h).card + (supp g).card) ≤
      3 * (supp h).card / 2 + 3 * (supp g).card / 2 + j + padicValNat 2 (m.descFactorial j) +
        j' + padicValNat 2 (m.descFactorial j') +
        ((∑ i ∈ supp h, gK m (h i)) + ∑ i ∈ supp g, gK m (g i)) +
        tauCL (2 * m) lo (∑ i, h i + ∑ i, g i) := by
  have hQ := Q_even m hm1 hm hw2 hcapE h g hne lo hloh hlog hatt
  have hE := EG_bound m hm1 hm ha3 hw2 hcapE (supp h).card (supp g).card j j' hj hp hj' hp' hn hjj
    hjm hjm'
  rw [if_neg (by omega)] at hQ
  omega

/-- **Core**: with `F k = v₂ (m.descFactorial k)`, `r = ⌈p/2⌉`, `r' = ⌈p'/2⌉`, `q = ⌈(j+j')/2⌉`,
`G = ∑ gK` over the labelled rows and `τ = tauCL (2m) lo (∑ h + ∑ g)`:
`q + F q + 1 + F r + F r' + 2(p + p') ≤ ⌊3p/2⌋ + ⌊3p'/2⌋ + j + F j + j' + F j' + G + τ`,
i.e. `E_col + ∑(gK - 2) + τ ≥ 1` (`E_col = ⌊3p/2⌋ + j + F j + ⌊3p'/2⌋ + j' + F j' - q - F q - F r - F r'`,
`G - 2(p+p') = ∑ (gK - 2)`). -/
theorem margin_even_core_lo (m : ℕ) (hm1 : 1 ≤ m) (hm : m % 2 = 0)
    (ha3 : 3 ≤ padicValNat 2 m)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (hcapE : ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    (h g : Fin (2 * m) → ℕ) (hne : (supp h).Nonempty ∨ (supp g).Nonempty)
    (lo : ℕ) (hlo1 : 1 ≤ lo) (hloh : ∀ i, h i ≠ 0 → lo ≤ h i) (hlog : ∀ i, g i ≠ 0 → lo ≤ g i)
    (hatt : (∃ i, h i ≠ 0 ∧ lo = h i) ∨ (∃ i, g i ≠ 0 ∧ lo = g i))
    (j j' : ℕ) (hj : j ≤ (supp h).card) (hp : (supp h).card ≤ 2 * j)
    (hj' : j' ≤ (supp g).card) (hp' : (supp g).card ≤ 2 * j')
    (hjj : 1 ≤ j + j') (hjm : j ≤ m) (hjm' : j' ≤ m) :
    (j + j' + 1) / 2 + padicValNat 2 (m.descFactorial ((j + j' + 1) / 2)) + 1 +
        padicValNat 2 (m.descFactorial (((supp h).card + 1) / 2)) +
        padicValNat 2 (m.descFactorial (((supp g).card + 1) / 2)) +
        2 * ((supp h).card + (supp g).card) ≤
      3 * (supp h).card / 2 + 3 * (supp g).card / 2 + j + padicValNat 2 (m.descFactorial j) +
        j' + padicValNat 2 (m.descFactorial j') +
        ((∑ i ∈ supp h, gK m (h i)) + ∑ i ∈ supp g, gK m (g i)) +
        tauCL (2 * m) lo (∑ i, h i + ∑ i, g i) := by
  by_cases hn : (supp h).card + (supp g).card = 1
  · exact margin_even_core_lo_single m hm1 hw2 h g hn lo hloh hlog hatt j j' hj hp hj' hp'
  · have hpos : 0 < (supp h).card + (supp g).card := by
      rcases hne with hne | hne
      · have := Finset.card_pos.mpr hne; omega
      · have := Finset.card_pos.mpr hne; omega
    exact margin_even_core_lo_multi m hm1 hm ha3 hw2 hcapE h g hne lo hlo1 hloh hlog hatt (by omega)
      j j' hj hp hj' hp' hjj hjm hjm'

/-- `harith` from the core. -/
theorem harith_of_core_lo (m : ℕ) (hm1 : 1 ≤ m) (hm : m % 2 = 0)
    (ha3 : 3 ≤ padicValNat 2 m)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (hcapE : ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    (h g : Fin (2 * m) → ℕ) (hne : (supp h).Nonempty ∨ (supp g).Nonempty)
    (lo : ℕ) (hlo1 : 1 ≤ lo) (hloh : ∀ i, h i ≠ 0 → lo ≤ h i) (hlog : ∀ i, g i ≠ 0 → lo ≤ g i)
    (hatt : (∃ i, h i ≠ 0 ∧ lo = h i) ∨ (∃ i, g i ≠ 0 ∧ lo = g i))
    (j j' : ℕ) (hj : j ≤ (supp h).card) (hp : (supp h).card ≤ 2 * j)
    (hj' : j' ≤ (supp g).card) (hp' : (supp g).card ≤ 2 * j')
    (hjj : 1 ≤ j + j') (hjm : j ≤ m) (hjm' : j' ≤ m) :
    2 * padicValNat 2 ((2 * m).factorial) + s2 m + 1 ≤
      (∑ i ∈ supp h, gK m (h i)) + (∑ i ∈ supp g, gK m (g i)) + j + j' +
      padicValNat 2 ((2 * m - (supp h).card).factorial) +
      padicValNat 2 ((2 * m - (supp g).card).factorial) +
      padicValNat 2 ((2 * m - j - j').choose (m - j)) + tauCL (2 * m) lo (∑ i, h i + ∑ i, g i) := by
  have hpm : (supp h).card ≤ 2 * m := by simpa using card_le_univ (supp h)
  have hpm' : (supp g).card ≤ 2 * m := by simpa using card_le_univ (supp g)
  have hcore := margin_even_core_lo m hm1 hm ha3 hw2 hcapE h g hne lo hlo1 hloh hlog hatt j j' hj hp hj' hp' hjj hjm hjm'
  have hD := padicValNat_two_mul_descFactorial m (supp h).card hpm
  have hD' := padicValNat_two_mul_descFactorial m (supp g).card hpm'
  have hDJ := padicValNat_two_mul_descFactorial m (j + j') (by omega)
  have hfac : padicValNat 2 (2 * m - (supp h).card).factorial +
      padicValNat 2 ((2 * m).descFactorial (supp h).card) = padicValNat 2 (2 * m).factorial := by
    rw [← padicValNat.mul (Nat.factorial_ne_zero _) (descF_ne_em _ _ hpm),
      Nat.factorial_mul_descFactorial hpm]
  have hfac' : padicValNat 2 (2 * m - (supp g).card).factorial +
      padicValNat 2 ((2 * m).descFactorial (supp g).card) = padicValNat 2 (2 * m).factorial := by
    rw [← padicValNat.mul (Nat.factorial_ne_zero _) (descF_ne_em _ _ hpm'),
      Nat.factorial_mul_descFactorial hpm']
  have hCne : (2 * m - j - j').choose (m - j) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hBne : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hmj : m.descFactorial j ≠ 0 := descF_ne_em _ _ hjm
  have hmj' : m.descFactorial j' ≠ 0 := descF_ne_em _ _ hjm'
  have hG2 := congrArg (padicValNat 2) (choose_mul_descFactorial m j j' hjm hjm')
  rw [padicValNat.mul hCne (descF_ne_em _ _ (by omega)),
    padicValNat.mul (mul_ne_zero hBne hmj) hmj', padicValNat.mul hBne hmj,
    padicValNat_centralBinom] at hG2
  have hl : 3 * (supp h).card / 2 + ((supp h).card + 1) / 2 = 2 * (supp h).card := by omega
  have hl' : 3 * (supp g).card / 2 + ((supp g).card + 1) / 2 = 2 * (supp g).card := by omega
  omega

/-- The even family, (complete: `EG_bound` is proved in `EvenEG.lean`). -/
theorem permanent_ne_zero_even_of_core_lo (m : ℕ) (hm1 : 1 ≤ m) (hm : m % 2 = 0)
    (ha3 : 3 ≤ padicValNat 2 m)
    (hw2 : ∀ k, 1 ≤ k → k ≤ 4 * m - 1 →
      padicValNat 2 ((4 * m - 1).choose k) + 2 ≤ k + k % 2)
    (hcapE : ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1)
    :
    (OMA.S_oeis_a397445.krawtchouk (4 * m)).permanent ≠ 0 :=
  permanent_ne_zero_even_lo m hm1 (fun k hk hk' => by have := hw2 k hk hk'; omega)
    (fun h g lo hlo1 hloh hlog hatt hne j j' hj hp hj' hp' hjj hjm hjm' =>
      harith_of_core_lo m hm1 hm ha3 hw2 hcapE h g hne lo hlo1 hloh hlog hatt j j' hj hp hj' hp' hjj hjm hjm')

end KrawDev
