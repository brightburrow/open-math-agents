import KrawDev.Gen

/-!
# GP. Pieces of GM1 (`margin_gen`)

`F k = v₂ (m.descFactorial k)`, `a_i = v₂ (m - i)`; `m` odd, `P3 : a_i ≤ 4i - 2` (`1 ≤ i < m`).
GM1 follows from GP1 (upper bound on `F u`), GP2 (lower bound on a block `F b - F a`) and GP3
(pure arithmetic, main thread).
-/

namespace KrawDev

/-- **GP1** Upper bound on `F u`. With `o = ⌊u/2⌋` (number of odd `i < u`): the dominant index
`i*` is odd (`a_i = 0` for even `i`), `a_{i*} ≤ 4 i* - 2 ≤ 8o - 6`; every other odd `i < u` has
`a_i ≤ v₂ (i - i*)` (G3), and those sum to at most `(o - 1) + v₂ ((o-1)!)`
(the differences are `2t` with `t` running over two blocks of total length `o - 1`). -/
theorem F_upper (m : ℕ) (hm : m % 2 = 1)
    (hP3 : ∀ i, 1 ≤ i → i < m → padicValNat 2 (m - i) ≤ 4 * i - 2)
    (u : ℕ) (hu : u ≤ m) (ho : 1 ≤ u / 2) :
    padicValNat 2 (m.descFactorial u) + 8 + s2 (u / 2 - 1) ≤ 10 * (u / 2) := by
  sorry

/-- **GP2** Lower bound on a block: `m (m-1) ⋯` from index `a` to `b - 1` is a product of `b - a`
consecutive integers (divisible by `(b - a)!`), and each odd index gives an even factor. -/
theorem F_block (m : ℕ) (hm : m % 2 = 1) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m) :
    padicValNat 2 (m.descFactorial a) +
        max (padicValNat 2 ((b - a).factorial)) (b / 2 - a / 2) ≤
      padicValNat 2 (m.descFactorial b) := by
  sorry

end KrawDev
