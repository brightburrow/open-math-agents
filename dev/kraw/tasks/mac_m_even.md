# Mac task: does the half-matrix 2-adic route work for n ≡ 0 mod 8 (m = n/4 even)?

Step: `oeis-a397445.R1.H1.R1.H2` (n > 0, 8 | n, n not a power of 2). Open, larger than the n ≡ 4 mod 32 sliver.

`paired_blocks_cert` holds for every n = 4m. The current proof assumes m odd in three places:
the margin identity (G1/G2: F k = v2 (m)_k), the leading term V, and P3 / the weight condition
(GM2 p3_of_weights uses m odd for even i).

Numbers only (Sonnet, batch, short report into dev/kraw/scans/m_even_out.txt):
1. Leading all-zero term: v2 exactly = V? For m even, compute v2 of the S-sum Σ_{|S|=m} N_S(0) N_{S^c}(0) and
   whether a single other bucket ties it.
2. Row side: min gain g(k) = k + [k odd] − v2 C(4m−1, k) over labels k, for m even (m = 2^a·odd, a = 1..6).
   Which labels are deficient (g < 2), as a function of a and the odd part?
3. Column side: exact margin E_col with F k = v2 (m)_k (same identity? re-derive G1 for m even:
   check numerically by computing v2 of the column bucket for single-label terms vs the formula).
4. Exact bucket model (bucketdp.py / h2a_air.py machinery) for m even, m ≤ 300, ≤ 8 labelled rows:
   min bucket margin, and which multisets fail per-term but pass per-bucket.
Exclude n = 2^h (m = 2^(h−2)), proved elsewhere. Report: for which (a, odd part) does every bucket clear V.
