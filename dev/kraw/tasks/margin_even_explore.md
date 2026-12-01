# Mac task (Sonnet, numbers): find a provable chain for margin_even_core (EvenMargin.lean)
Etot := E_col + Σ_r (g(k_r) − 2) + τ(K) ≥ 1, E_col with F = v2 (m)_k, τ(K) = tauC(2m, K), K = Σ labels.
Facts: for m even (a = v2 m), F(k) = a + G(k) for k ≥ 1 with G(k) = Σ_{1≤s<⌈k/2⌉}(1 + v2(m/2 − s));
v2 C(2m, t+1) = a + 1 − v2(t+1) + v2 C(2m−1, t); v2 C(2m−1, t) = v2 C(m−1, ⌊t/2⌋);
g(k) = k + k%2 − v2 C(m−1, ⌊k/4⌋).
Test which of these candidate decompositions hold over the scan sets (weight-OK even m ≤ 3000 all shapes/labels you can,
plus the cap-max spike m's), and report the min of each piece:
C1: E1 := E_col + a ≥ 1 (both sides; one side), i.e. the old-style margin with G.
C2: per-row: g(k) − 2 + (a + 1 − v2(k+1) + v2 C(m−1,⌊k/2⌋)) − a ≥ 0, i.e. one row "pays" its own label's τ loss.
C3: τ(K) ≥ min_r [a + 1 − v2(k_r+1) + v2 C(m−1, ⌊k_r/2⌋)] − (something)? Measure τ(K) − min_r τ(k_r) over
    multisets (if τ(K) is governed by the largest label rather than K, the proof is per-row).
C4: Etot ≥ (E1 − 1) + min_r [g(k_r) − 2 + τ(k_r) − a] + 1 + Σ_{other rows}(g − 2).
Report the minima and the first failure of each, so I can pick the chain.
