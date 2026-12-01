`per K_n ≠ 0` for `n = 4m`, `m` odd, under the cap `v₂(n - t) ≤ 3t/4 + 3` (`t ≡ 4 mod 8`, `12 ≤ t < n`),
by the half-matrix 2-adic regrouping of `oeis-a397445.R1.H1.R1.H1.R1.H1`, generalised to odd `m`.

Rows: the weight condition (implied by the cap, WF2) gives `2^(v₂ C(4m-1, 2i) + 2)` per labelled row.
Columns: with `F k = v₂ (m)_k`, the exact margin identity (G1, G2) reduces every non-leading term to
`E ≥ 1` for the prefix sums of `v₂(m - i)`. On each window the dominant odd index `i*` pins all other
valuations (DI3), giving an explicit model `Fm` (capped Legendre sums `Ψc`); the cap `v₂(m - i) ≤ 3i + 1`
supplies the slack against a second spike (two spikes at the weight cap break the margin, see
dev/kraw/scans/GC1_counterexample.md). The leading all-zero term has valuation exactly `V`.
