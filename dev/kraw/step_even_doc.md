`per K_n ≠ 0` for `n = 4m` with `32 ∣ n` (`8 ∣ m`), `n` not a power of 2, under the weight condition and the cap
`v₂(n - t) ≤ 3t/4 + 3` (`t ≡ 0 mod 8`, `16 ≤ t < n`), by the half-matrix 2-adic regrouping of
`oeis-a397445.R1.H1.R1.H1.R1.H1` extended to even `m`.

Rows: the exact row gain `v₂ Rn ≥ v₂ C(n-1, 2i) + k + (k mod 2) - v₂ C(n-1, k)` for label `k`. Columns: placements are
regrouped by column shape and summed exactly over injective column tuples, using `Σ_{c<2m} C(c, t) = C(2m, t+1)` and
closure of `ℤ`-combinations of `C(c, t)` (`lo ≤ t ≤ K`) under products, which gives `2^τ` with
`τ = min_{lo ≤ t ≤ K} v₂ C(2m, t+1)`. This recovers the `v₂ m` that a termwise bound loses. The margin
`E + Σ(gK − 2) + τ ≥ 1` follows from a relaxed form of the odd-`m` core inequalities (via `m − 1`) plus a row/τ
estimate. The leading all-zero term has valuation exactly `V`.
