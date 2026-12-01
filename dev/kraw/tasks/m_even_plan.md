# Plan: n ≡ 0 mod 8 (m = n/4 even, a = v2 m ≥ 1), step `oeis-a397445.R1.H1.R1.H2`

Numbers: dev/kraw/scans/m_even_out.txt (Mac, 483d70be75). The leading term is exactly V, and the exact buckets clear V with
margin ≥ a + 1. The only per-term failure is structural:

**Where the per-term route loses a.** For m even, F(k) = v2 (m)_k = a + F₁(k − 1) for k ≥ 1, with F₁ the
falling-factorial valuation of m − 1 (odd). In E = Σ_s [⌊3p_s/2⌋ + j_s + F(j_s) − F(r_s)] − q − F(q), the
F-terms carry +a for each positive argument: +2 (j, j′) − 2 (r, r′) − 1 (q) when both sides are labelled, or
+1 − 1 − 1 for one side. So E = E₁ − a, where E₁ is the same expression with F₁(· − 1).
Two things are needed: (A) E₁ ≥ 1 (a GC1-type statement for the odd number m − 1 with index shift), and
(B) a column-side gain of ≥ a that the termwise col_bound throws away.

**(B) Exact column sums.** For fixed row labels (h, g), group placements (ψ, φ) by shape: which labelled rows share a
column, and on which side. A shape has t = j + j′ distinct columns c_1..c_t with weights w_b(c) = ∏_{r∈b} C(c, label_r).
Σ over distinct column tuples = Σ_π μ(π) ∏_{blocks β of π} Σ_{c<2m} ∏_{b∈β} w_b(c) (Möbius over set partitions;
μ(π) = ∏ (−1)^{|β|−1}(|β|−1)!). Each inner sum expands with C(c,k)C(c,l) = Σ_t C(t,k)C(k,t−l)C(c,t)
into Σ_t α_t Σ_{c<2m} C(c,t) = Σ_t α_t C(2m, t+1) (α_t ∈ ℕ, t ≥ 1), and
v2 C(2m, t+1) = 1 + a + v2 C(2m−1, t) − v2(t+1) ≥ 1 + a − v2(t+1).
So every Möbius block gains about a. But the C(2m − |I| − |J|, m − |I|) factor depends on the shape only through
(|I|, |J|), so it factors out of the shape sum. Hence the column bucket for a shape is
2^{j+j′} C(2m−j−j′, m−j) · Σ_π μ(π) ∏_β (Σ_t α_{β,t} C(2m, t+1)).
Lemma B: v2 of that ≥ (per-term bound) + a − (small loss from v2(t+1), at most log2(max label + 1) per block).
The loss must be covered by E₁'s slack; check numerically: min over shapes of E₁ + gain_B − a.

**Lean cost estimate.** (B) is new combinatorics: shape decomposition, the Möbius/distinct-sum identity, the
product-of-binomials expansion, and the hockey-stick sum. That's several days. (A) reuses the GC1 machinery
(window model, cores) with a shifted index; plausibly 1–2 days if the cores transfer.

**Mac numeric checks before any Lean (Sonnet):**
1. E₁ ≥ 1? Compute E₁ (shifted F₁) over all (p, j, p′, j′) for even m ≤ 2000 and adversarial m (m − 1 with
   big v2 spikes). If E₁ fails, report the failing cases.
2. Lemma B's precise slack: for shapes with ≤ 4 labelled rows and labels ≤ 12, min over shapes of
   v2(shape column sum) − (termwise bound) − a. Is it ≥ −(something small), and is E₁ − a + that ≥ 1?
3. Robustness: mixed multisets with ≥ 4 rows at m ∈ {96, 192, 384, 258, 1026}, and labels up to 40 for single rows
   at m up to 5000.
