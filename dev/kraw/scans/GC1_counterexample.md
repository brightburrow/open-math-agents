# GC1 (coupled_margin) is false for huge A: a double-spike family

Model (proved `Fs_eq_Fm`): below i* = 2A+1, `Fm k = Σ_{s<k/2} min(1+v2(A-s), e)`; above,
`Fm k = Ψ_e(A) + e + Ψ_e((k-2A-2)/2)` with `Ψ_e = Psic e` (`mlow_full_eq_psic`).

Family: `A = s* + 2^(8s*+1)·odd` (secondary spike `m_{s*} = 8s*+2`, the P3 maximum at the odd
index 2s*+1), `e = 8A+2` (primary spike at i*, also the P3 maximum), `q = r = 2A+2` (`Bq = Br = 0`),
`j' = 2s*+2`, `p' = 2j'-1` (so `r' = j'` and the j'-side block is empty),
`j = 2q - j' = 4A + 2 - 2s*`, `p = 4A+3`.

Then `RHS - LHS = 3p/2 + j + 3p'/2 + j' - q - e - [Ψ_e(A) - Ψ_e(B_j)]` with `B_j = A - s* - 1`,
and `Ψ_e(A) - Ψ_e(A-s*-1) = Σ_{t=A-s*}^{A} min(1+v2 t, e)` contains `t = A - s* = 2^(8s*+1)·odd`,
i.e. the secondary spike `8s*+2`, which nothing on the right pays for.

| s* | A                 | RHS − LHS (needs ≥ 0) | p, j, p', j'                          |
|----|-------------------|-----------------------|---------------------------------------|
| 1  | 513               | +1                    | 2055, 2051, 7, 4                      |
| 2  | 131074            | **−3**                | 524299, 524293, 11, 6                 |
| 3  | 33554435          | **−6**                | 134217743, 134217735, 15, 8           |
| 5  | 2199023255557     | **−14**               | 8796093022231, 8796093022219, 23, 12  |

Hand check, s* = 3 (A = 3 + 2^25, e = 8A+2, p = 4A+3, j = 4A-5, p' = 15, j' = 8):
base `⌊3p/2⌋ + j + ⌊3p'/2⌋ + j' - q - e = (6A+4) + (4A-5) + 22 + 8 - (2A+2) - (8A+2) = 25`,
`Ψ_e(A) - Ψ_e(A-4)` over `t = 2^25, 2^25+1, 2^25+2, 2^25+3` is `26 + 1 + 2 + 1 = 30`, so
`RHS - LHS = 25 - 30 - 1 = -6`.

P3 holds for every i (checked s < 100 directly; for larger s, v2(A-s) = v2(s-s*) ≤ log2 s ≪ 8s+1,
and above i* every term is ≤ e = 8A+2 < 4i-2). The same data are realised by an actual odd m
(m ≡ 2A+1 mod 2^(8A+2)), so GM1 `margin_gen` as stated (P3 only) also fails there.
Scripts: `high_lo.py` (found −2 at A = 2 + 3·2^17), `high_lo_spike.py`.
