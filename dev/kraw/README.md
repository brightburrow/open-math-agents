# KrawDev: Lean skeleton for `per K_n ≠ 0`, `n = 2^a - 4`

Branch `claude/kraw-2adic` of `brightburrow/open-math-agents`. Paper proof (section "Proved on paper"):
https://claude.ai/artifact/Bq6Ym7mQJx1cbMALNBkR17

Goal: `KrawDev.permanent_ne_zero_two_pow_sub_four : ∀ a ≥ 3, (krawtchouk (2^a - 4)).permanent ≠ 0`,
a new infinite family inside the open step `oeis-a397445.R1.H1.R1.H1` (n ≡ 4 mod 8). It builds on the merged
`OMA.R_oeis_a397445_R1_H1_R1.paired_blocks_cert`.

## Setup and checking

```
tools/oma.sh setup          # once: formal-conjectures checkout + Mathlib cache in .oma/
dev/kraw/setup.sh           # once: wires the merged A397445 modules + KrawDev into that checkout, builds all
dev/kraw/check.sh Valuations   # check ONE file (lake env lean; safe while others work)
```

Rules for parallel work:
* Edit only the file(s) of your group. Do not change any `theorem` statement or `Defs.lean`: other files
  rely on the exact statements. If a statement is wrong or unprovable, stop and report it (with a counterexample).
* Check with `dev/kraw/check.sh <File>` only; do not run `lake build` (the main thread rebuilds).
* Helper lemmas inside your own file are fine (prefix them `private`). No `sorry`, no `native_decide`, no new axioms.
* Do not commit; report back when your file has no `sorry`, and the main thread commits.

## Lemma list (file · name · depends on · sketch)

| Group | File | Lemma | Uses (statements only) | Proof sketch |
|---|---|---|---|---|
| A | `Basis.lean` | **B1** `krawtchouk_eq_sum_Rn` | — | `(1-x)^j = (1+x-2x)^j`; copy the private `krawtchouk_binomial_basis` proof from the merged R1.H1.R1 file and adapt to `Rn`. |
| A | `ColumnExpansion.lean` | **C0** `half_block_eq_sum` | B1 | `Matrix.permanent` = `∑σ ∏i`; rewrite entries with B1 (`castLE` value is `< 2m`, `range (4m)` labels), `Finset.prod_univ_sum`, `Finset.sum_comm`; reindex `σ ↦ ec.symm ∘ σ` (`Equiv.sum_comp`) to reach `N`. |
| B | `Valuations.lean` | **V0** `padicValNat_two_factorial` | — | `Nat.sub_one_mul_padicValNat_factorial`. |
| B | `Valuations.lean` | **V0'** `padicValNat_centralBinom` | V0 | `C(2m,m) = (2m)!/(m!)²`, `s2 (2m) = s2 m`. |
| B | `Valuations.lean` | **V1a** `weight_bound` | — | Kummer (`padicValNat_choose`): μ = 2^(b+2)−5 has one zero bit (bit 2); carries form one chain from bit 2 over set bits of k; L carries ⇒ k ≥ 2^(L+2)−4. |
| B | `Valuations.lean` | **V1b** `two_dvd_choose_even_odd` | — | `k * C(2r,k) = 2r * C(2r−1,k−1)` (`Nat.succ_mul_choose_eq`), k odd. |
| B | `Valuations.lean` | **V2** `falling_factorial_val` | V0 or direct | `2m − i = 2^(b+1) − (i+2)`, `0 < i+2 < 2^(b+1)` ⇒ `v2 (2m − i) = v2 (i+2)`; induct on p. |
| B | `Valuations.lean` | **V3** `binom_val` | V0 | Legendre on the three factorials; for `x ≤ 2^b − 1`, `s2 (2^b − 1 − x) = b − s2 x`; `s2 (2^(b+1) − 2 − J) = b + 1 − s2 (J+1)`. |
| B | `Rows.lean` | **R0** `Rn_zero` | — | unfold. |
| B | `Rows.lean` | **R1** `Rn_dvd` | V1a, V1b | `C(μ,k) C(μ−k,2i−k) = C(μ,2i) C(2i,k)` (`Nat.choose_mul`); valuations add; k ≥ 1. |
| B | `Rows.lean` | **R2** `prod_Rn_dvd` | R0, R1 | split the product over `supp h` / its complement; `Finset.prod_dvd_prod_of_dvd` style. |
| C | `ColumnRegroup.lean` | **C1** `N_eq_sum_Adm` | — | group bijections `e` by `ψ = (e ·).1` on `supp h` (`Finset.sum_fiberwise`); count extensions: `2^|img ψ| · (2m − p)!`; non-admissible ψ have none. Hardest combinatorics. |
| C | `ColumnRegroup.lean` | **C1'** `N_zero` | C1 or direct | all weights 1, `Fintype.card_equiv` = `(2m)!`. |
| D | `SubsetSum.lean` | **C2** `sum_halves_eq` | — | expand the product, swap sums, count `S` with `I ⊆ S ⊆ Jᶜ`, `|S| = m`: `C(2m−|I|−|J|, m−|I|)` (`Finset.card_powersetCard`-style bijection with subsets of the free columns). |
| D | `ColBound.lean` | **K** `col_bound` | C1, C2, V0, V2, V3 | see the file header: per-term valuation ≥ 2 v2(2m)! + s2 m + 1 after the extra `2^(2p+2p')`; `Finset.dvd_sum`. |
| main | `Main.lean` | **LEAD**, **M**, **M'** | everything | assembly (main thread). |
