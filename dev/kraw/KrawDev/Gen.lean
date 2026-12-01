import KrawDev.Defs

/-!
# G. Settled lemmas for the general odd-`m` case (n ≡ 12, 20, 28 mod 32)

Paper outline: doc section "Toward n ≡ 12, 20, 28 mod 32". These four facts are settled and
independent; the two remaining steps (e-free and e-surviving margin bounds) will use them.
-/

namespace KrawDev

open Finset

/-- **G1** Even/odd split of the falling factorial `(2m)_p`: the even factors are `2(m - s)`,
`s < ⌈p/2⌉`. -/
theorem padicValNat_two_mul_descFactorial (m p : ℕ) (hp : p ≤ 2 * m) :
    padicValNat 2 ((2 * m).descFactorial p) =
      (p + 1) / 2 + padicValNat 2 (m.descFactorial ((p + 1) / 2)) := by
  sorry

/-- **G2** Exact identity behind the subset count:
`C(2m - j - j', m - j) · (2m)_{j+j'} = C(2m, m) · (m)_j · (m)_{j'}`. -/
theorem choose_mul_descFactorial (m j j' : ℕ) (hj : j ≤ m) (hj' : j' ≤ m) :
    (2 * m - j - j').choose (m - j) * (2 * m).descFactorial (j + j') =
      (2 * m).choose m * m.descFactorial j * m.descFactorial j' := by
  sorry

/-- **G3** At most one large valuation in a window: two numbers `m - i`, `m - i'` divisible by
`2^t` have indices differing by a multiple of `2^t`. -/
theorem min_padicValNat_sub_le (m i i' : ℕ) (hii' : i < i') (hi' : i' < m) :
    min (padicValNat 2 (m - i)) (padicValNat 2 (m - i')) ≤ padicValNat 2 (i' - i) := by
  sorry

/-- **G4** Kummer bound linking the dominant valuation to the weight at label `4 i₀`:
if `2^(e+2) ∣ n - 4 i₀` (i.e. `2^e ∣ m - i₀`), then the carries of `4 i₀ + (n - 1 - 4 i₀)`
are at least `e - v₂ i₀`. -/
theorem kummer_label_bound (n i0 e : ℕ) (hi0 : 1 ≤ i0) (hlt : 4 * i0 < n)
    (hdvd : 2 ^ (e + 2) ∣ n - 4 * i0) :
    e ≤ padicValNat 2 ((n - 1).choose (4 * i0)) + padicValNat 2 i0 := by
  sorry

end KrawDev
