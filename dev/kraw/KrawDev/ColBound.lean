import KrawDev.ColumnRegroup
import KrawDev.SubsetSum
import KrawDev.Valuations

/-!
# K. The column-side bound (the heart of the argument)

For `m = 2^b - 1` and labels `h, g` not both zero, every term of
`∑_{|S| = m} N S h * N Sᶜ g` beats the leading valuation.

Proof plan:
1. Rewrite both `N` with **C1** and the double sum over `S` with **C2**
   (`X = Adm h`, `I = img`, `a ψ = 2^|img ψ| (2m - p)! wt h ψ`; same for `g`).
2. Each surviving term is `2^(j + j') (2m - p)! (2m - p')! wt wt' C(2m - j - j', m - j)` with
   `p = |supp h|`, `j = |img ψ| ≤ p`, `j = 0 ↔ p = 0`.
3. Valuation: by **V2**, `v2 (2m - p)! = v2 (2m)! - v2 (p+1)!`; by **V0** `v2 (p+1)! = p + 1 - s2 (p+1)`;
   by **V3** `v2 C(...) = s2 m - 1 + s2 (j+j'+1) - s2 j - s2 j'`. With the extra `2^(2p + 2p')`:
   total − (2 v2 (2m)! + s2 m) = (j - s2 j) + (j' - s2 j') + (p - 1 + s2 (p+1)) + (p' - 1 + s2 (p'+1))
   + s2 (j+j'+1) - 1 ≥ 1, since `p - 1 + s2 (p+1) ≥ 1` for `p ≥ 1`, `= 0` for `p = 0`, and `s2 (·+1) ≥ 1`.
4. A sum of terms each divisible by `2^E` is divisible by `2^E` (`Finset.dvd_sum`).
-/

namespace KrawDev

open Finset

private lemma s2_pos_ne {n : ℕ} (h : n ≠ 0) : 0 < s2 n := by
  unfold s2
  have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h
  have h1 := Nat.getLast_digit_ne_zero 2 h
  have h2 : (Nat.digits 2 n).getLast hne ∈ Nat.digits 2 n := List.getLast_mem hne
  have := List.le_sum_of_mem h2
  omega

private lemma two_pow_val_dvd (n : ℕ) : ∃ k : ℤ, (n : ℤ) = 2 ^ padicValNat 2 n * k := by
  obtain ⟨k, hk⟩ := (pow_padicValNat_dvd : 2 ^ padicValNat 2 n ∣ n)
  exact ⟨k, by exact_mod_cast hk⟩

private theorem col_bound_aux (b m : ℕ) (hm : 2 ^ b - 1 = m) (h g : Fin (2 * m) → ℕ)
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
  set j := (img ψ).card with hj
  set j' := (img φ).card with hj'
  -- facts
  have hV2 := falling_factorial_val b p (by omega)
  have hV2' := falling_factorial_val b p' (by omega)
  have hV0 := padicValNat_two_factorial (p + 1)
  have hV0' := padicValNat_two_factorial (p' + 1)
  have hVj := padicValNat_two_factorial j
  have hVj' := padicValNat_two_factorial j'
  have hV3 := binom_val b j j' (by omega) (by omega)
  rw [hm] at hV2 hV2' hV3
  have hs1 := s2_pos_ne (n := p + 1) (by omega)
  have hs2 := s2_pos_ne (n := p' + 1) (by omega)
  have hs3 := s2_pos_ne (n := j + j' + 1) (by omega)
  have hpos : 1 ≤ p ∨ 1 ≤ p' := by
    rcases hne with hne | hne
    · left; exact card_pos.mpr hne
    · right; exact card_pos.mpr hne
  obtain ⟨k1, hk1⟩ := two_pow_val_dvd (2 * m - p).factorial
  obtain ⟨k2, hk2⟩ := two_pow_val_dvd (2 * m - p').factorial
  obtain ⟨k3, hk3⟩ := two_pow_val_dvd ((2 * m - j - j').choose (m - j))
  rw [hk1, hk2, hk3]
  set e1 := padicValNat 2 (2 * m - p).factorial
  set e2 := padicValNat 2 (2 * m - p').factorial
  set e3 := padicValNat 2 ((2 * m - j - j').choose (m - j))
  have hle : 2 * padicValNat 2 ((2 * m).factorial) + s2 m + 1 ≤
      2 * p + 2 * p' + j + j' + e1 + e2 + e3 := by
    rcases hpos with hpos | hpos <;> omega
  have : (2 : ℤ) ^ (2 * p + 2 * p') * ((2 : ℤ) ^ j * (2 ^ e1 * k1) * wt h ψ *
      ((2 : ℤ) ^ j' * (2 ^ e2 * k2) * wt g φ) * (2 ^ e3 * k3)) =
      (2 : ℤ) ^ (2 * p + 2 * p' + j + j' + e1 + e2 + e3) * (k1 * wt h ψ * k2 * wt g φ * k3) := by
    simp only [pow_add]; ring
  rw [this]
  exact Dvd.dvd.mul_right (pow_dvd_pow 2 hle) _

/-- **K** -/
theorem col_bound (b : ℕ) (hb : 1 ≤ b) (h g : Fin (2 * (2 ^ b - 1)) → ℕ)
    (hne : (supp h).Nonempty ∨ (supp g).Nonempty) :
    (2 : ℤ) ^ (2 * padicValNat 2 ((2 * (2 ^ b - 1)).factorial) + s2 (2 ^ b - 1) + 1) ∣
      (2 : ℤ) ^ (2 * (supp h).card + 2 * (supp g).card) *
        ∑ S ∈ (univ : Finset (Finset (Fin (2 * (2 ^ b - 1))))).filter
            (fun S => S.card = 2 ^ b - 1),
          N S h * N Sᶜ g := by
  have _ := hb
  exact col_bound_aux b _ rfl h g hne

end KrawDev
