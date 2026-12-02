import KrawDev.EvenMargin

/-!
# Cap for even `m` in `n`-form

`v₂(n - t) ≤ 3t/4 + 3` for `t ≡ 0 (mod 8)`, `16 ≤ t < n` gives `hcapE` (`v₂(m - i) ≤ 3i + 1` for even `i ≥ 4`).
-/

namespace KrawDev

theorem hcapE_of_cap16 (m : ℕ)
    (hc : ∀ t : ℕ, t % 8 = 0 → 16 ≤ t → t < 4 * m → padicValNat 2 (4 * m - t) ≤ 3 * t / 4 + 3) :
    ∀ i, 4 ≤ i → i % 2 = 0 → i < m → padicValNat 2 (m - i) ≤ 3 * i + 1 := by
  intro i hi4 hi him
  have h := hc (4 * i) (by omega) (by omega) (by omega)
  have h4 : padicValNat 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  rw [show 4 * m - 4 * i = 4 * (m - i) by omega, padicValNat.mul (by norm_num) (by omega), h4] at h
  omega

theorem ha3_of_mod32 (m : ℕ) (h : (4 * m) % 32 = 0) (hm : 0 < m) : 3 ≤ padicValNat 2 m := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← padicValNat_dvd_iff_le (by omega)]
  omega

end KrawDev
