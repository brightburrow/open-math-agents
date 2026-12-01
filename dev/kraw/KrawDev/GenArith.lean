import KrawDev.Gen

/-!
# GA. The arithmetic core of GM1 (`margin_arith`)

Pure ℕ inequality. `B1, B2` stand for the block lower bounds (GP2) of `F j - F (max r q)` and
`F j' - F r'`; `Fu` for `F (min r q)` with its upper bound GP1 (`r = ⌈p/2⌉`, `q = ⌈(j+j')/2⌉`).
Checked exhaustively for all `j < 200` (worst slack exactly 1, e.g. `p = 131, j = 129, p' = j' = 2`).
-/
namespace KrawDev

theorem margin_arith (p j p' j' B1 B2 Fu : ℕ) (hj : j ≤ p) (hp : p ≤ 2 * j) (hj' : j' ≤ p')
    (hp' : p' ≤ 2 * j') (hjj : j' ≤ j) (hpos : 0 < p)
    (hB1a : (j - max ((p + 1) / 2) ((j + j' + 1) / 2)) ≤ B1 + s2 (j - max ((p + 1) / 2) ((j + j' + 1) / 2)))
    (hB1b : j / 2 - max ((p + 1) / 2) ((j + j' + 1) / 2) / 2 ≤ B1)
    (hB2a : j' - (p' + 1) / 2 ≤ B2 + s2 (j' - (p' + 1) / 2))
    (hB2b : j' / 2 - (p' + 1) / 2 / 2 ≤ B2)
    (hFu0 : min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 = 0 → Fu = 0)
    (hFu : 1 ≤ min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 →
      Fu + 8 + s2 (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2 - 1) ≤
        10 * (min ((p + 1) / 2) ((j + j' + 1) / 2) / 2)) :
    (j + j' + 1) / 2 + Fu + 1 ≤ 3 * p / 2 + j + (3 * p' / 2 + j') + B1 + B2 := by
  sorry
end KrawDev
