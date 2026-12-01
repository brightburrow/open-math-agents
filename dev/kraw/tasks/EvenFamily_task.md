# Mac task (Sonnet): plumbing for m even, file dev/kraw/KrawDev/EvenFamily.lean
Mirror GenFamily.lean (Rn_dvd_gen, prod_Rn_dvd_gen, col_bound_gen, permanent_ne_zero_gen) for n = 4m, m even,
leaving the arithmetic as an explicit HYPOTHESIS `harith` (to be discharged later by EvenMargin.lean). No sorry.

1. Rows: with gK k := k + k % 2 − v2 C(4m−1, k) (RowGain.Rn_gain), the product over rows gives
   2^(Σ_i v2 C(4m−1, 2i)) · 2^(Σ_{i ∈ supp h} gK (h i)) ∣ ∏_i Rn (4m) (2i) (h i). (Rn_gain needs k ≤ 2i, else Rn = 0.)
2. col_bound_even: for h g with (supp h ∪ supp g) nonempty, writing p = |supp h|, Gh = Σ_{supp h} gK, K = Σ h + Σ g,
   V := 2 v2 (2m)! + s2 m (check: is that still the leading valuation for even m? the Mac scan said the leading term is
   exactly V for any m; reuse/generalize the existing leading-term lemma, and say whether it assumed m odd):
   2^(V+1) ∣ 2^(Gh + Gg) · Σ_{|S|=m} N S h · N Sᶜ g,
   assuming harith : ∀ j j', j ≤ p → p ≤ 2j → j' ≤ p' → p' ≤ 2j' → 1 ≤ j + j' → j ≤ m → j' ≤ m →
     V + 1 ≤ Gh + Gg + j + j' + v2 (2m−p)! + v2 (2m−p')! + v2 C(2m−j−j', m−j) + tauC (2m) K.
   Route: as col_bound_gen up to sum_halves_eq, then regroup the (ψ, φ) double sum by (|img ψ|, |img φ|)
   (the factor 2^{j+j'}(2m−p)!(2m−p')! C(2m−j−j', m−j) is constant on each group), and use shape_sum_dvd per group.
3. permanent_ne_zero_even: (krawtchouk (4m)).permanent ≠ 0 from the leading term + col_bound_even, with harith
   quantified over all h g (state it as a hypothesis of the theorem, in the shape that item 2 needs).
Report the final statements.
