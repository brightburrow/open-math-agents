`per K_n ≠ 0` for `n = 4m`, `m` odd, under the weight condition and the cap `v₂(n - t) ≤ 3t/4 + 3` for
`t ≡ 4 mod 8`, `28 ≤ t < n` (the cap may fail at `t = 20`), by the half-matrix 2-adic regrouping of
`oeis-a397445.R1.H1.R1.H1.R1.H1`, generalised to odd `m`.

Rows: the weight condition gives `2^(v₂ C(4m-1, 2i) + 2)` per labelled row. Columns: with
`F k = v₂ (m)_k`, the exact margin identity reduces every non-leading term to `E ≥ 1` for the prefix sums of
`v₂(m - i)`. On each window the dominant odd index `i*` pins all other valuations, giving an explicit model
`Fm` (capped Legendre sums `Ψc`). The cap `v₂(m - i) ≤ 3i + 1` for odd `i ≥ 7` supplies the slack against a
second spike; a spike at `i ≤ 5` (at most the weight bound) is absorbed by the small-index slack
(`core_low_smallD_pure_s2`, `core_high_lo_big_s2`). The leading all-zero term has valuation exactly `V`.
