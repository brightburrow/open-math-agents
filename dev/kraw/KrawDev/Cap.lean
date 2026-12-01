import KrawDev.WeightFail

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
