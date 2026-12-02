# Mac task: E_G ≥ 3 for n ≥ 2 rows (even m), the analogue of GC1. Numbers first, then Lean.
Notation: m even, a = v2 m, E_G = E + a where E is the E of margin_even_core_lo (F k = v2 (m)_k). For n = p + p′ ≥ 2 the
target is E_G ≥ 3 (scan: min 3, at n = 2, 5, 6), and separately Q := τ − a + Σ(gK−2) ≥ −2 (numbers: n ≤ 4).
Hypotheses: even weight (v2(m−i) ≤ 4i − 2 + v2 i for even i), hcapE (v2(m−i) ≤ 3i + 1 for even i ≥ 8).

Model (mirror of Coupled.lean, shifted by one index): on the window, pick the dominant EVEN index i* = 2A (including
i = 0, where v2 m = a), e = v2(m − i*). Then v2(m − i) = min(v2|i − i*|, e) for even i ≠ i*, 0 for odd i
(dominant_exact). So F(k) = Σ_{i<k} v(i) with v the "aseq" whose centre sits at the even index 2A:
F_even(A, e, k) = Fs_odd(A′, e, k + 1) with i*_odd = 2A′ + 1 = 2A + 1, i.e. A′ = A (the odd model shifted by one).
Identity (checked): with M = m − 1, E_G(p, j, p′, j′) = E_odd(M; p − 2, j − 1, p′ − 2, j′ − 1) + 7 when p > j and p′ > j′.

Steps:
1. Restate E_G ≥ 3 as an inequality in Fs A e with shifted arguments (k+1). Check the restatement numerically.
2. Split into cores exactly as Coupled/CoreLow/CoreHigh/CoupledFinal do for the odd model (low: u ≤ i*, high: u > i*;
   j′ small/big, etc.). For each core, test whether the CRUDE bounds (Psic ≤ 2x, Psic ≥ x, psic_mono, psic_superadd,
   Fm monotone, Fm_high_eq, and hcapE in model form e ≤ 6A + 1 for A ≥ 4 [i* = 2A ≥ 8], weight e ≤ 8A − 2 + v2(2A))
   close it with omega. Report which cores need exact Psic accounting, with the tight cases.
3. Then Lean, one core per file (EvenCoreLow.lean, EvenCoreHigh.lean, EvenCoupled.lean), mirroring the odd files, ending in
   a theorem that discharges the E_G ≥ 3 part of margin_even_core_lo_multi. Q ≥ −2 is EliteDesk's (number theory).
Use all cores for scans.
