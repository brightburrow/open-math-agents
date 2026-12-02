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

## Lemma B, paper (EliteDesk, 22:30Z)
Shape sum D = Σ_π μ(π) ∏_{β∈π} T_β, T_β = Σ_{c<2m} ∏_{b∈β} w_b(c). Every label is ≥ 1, so
∏_{b∈β} w_b(c) = Σ_t α_{β,t} C(c,t) with α ∈ ℕ supported on t ∈ [max label in β, sum of labels in β], and
T_β = Σ_t α_{β,t} C(2m, t+1). Hence v2 T_β ≥ τ_β := min_{t ∈ supp α_β} v2 C(2m, t+1), and since every π has ≥ 1 block
and the other factors are integers: **v2 D ≥ min_β τ_β ≥ τ := min over t ∈ [1, K] reachable of v2 C(2m, t+1)**,
K = total label sum. Note v2 C(2m, t+1) = 1 + a − v2(t+1) + v2 C(2m−1, t).
(Crude: ≥ a + 1 − ⌊log2(K+1)⌋. Too weak for one row with a large label, where the exact value C(2m,k+1) is needed.)

**Inequality to prove (with the τ form):** for every term, E₁ − a + Σ_rows (g(k_r) − 2) + τ_shape ≥ 1, where
τ_shape = min over blocks β of the shape's Möbius blocks... simplest provable version: τ_shape := min over t in
[max label, K] of v2 C(2m, t+1) with α_t ≠ 0 (single-block π, coarsest; all others are ≥ it).

Mac check (Sonnet): compute, for even m in the scan set and the cap-max spike m's, min over terms of
LHS_τ = E₁ − a + Σ(g−2) + min_{β} min_{t∈supp α_β} v2 C(2m,t+1), using the exact supports of α (products of
C(c,k)). Report the min and the worst cases. If LHS_τ ≥ 1 everywhere, Lemma B in τ form is what we formalize
(no exact D needed). If not, report where it fails and by how much.

## Result of the τ check (Mac e3e17c8ef6) and the route (EliteDesk 22:30Z)
LHS_τ = E_col + Σ(g−2) + τ ≥ 1 for every weight-OK even m tested, min 1 only at trivial shapes. So we formalize the τ form:
**(B′)** v2 Σ_shape ≥ τ_shape (Möbius + product basis + Σ_{c<2m} C(c,t) = C(2m,t+1) + "integer factors ≥ 0");
**(A′)** the arithmetic inequality LHS_τ ≥ 1.

Key observation for (A′): for m = 2m′ even, v2(m − i) = 0 for odd i, and v2(m − 2s) = 1 + v2(m′ − s), with
v2(m) = 1 + v2(m′) at s = 0. So F_even(k) = Σ_{s < ⌈k/2⌉} (1 + v2(m′ − s)) = Mlow m′ ∞ ⌈k/2⌉ = Fm m′ e (k + 1)
for k ≤ m (window below i* = 2m′ + 1). This is the odd-case low model (Coupled.lean, A := m′) shifted by one index, and
the in-window dominant spike plays the role of s0 in core_low. Plan: restate E_col for even m as the odd model at
shifted arguments (j+1, r+1, q+1, …), then redo core_low-style casework. CL4-type tight cases need the cap
(t ≥ 32 ⇔ even i ≥ 8 ⇔ s ≥ 4), and τ + Σ(g−2) are extra slack terms.
Next: paper casework for (A′) (EliteDesk), then Lean split into Sonnet tasks: (B′) combinatorics [new file
ColumnExact.lean], (A′) arithmetic [EvenMargin.lean], assembly [EvenFamily.lean], reduction R1.H1.R1.H2.R1.

## Lean design (EliteDesk 22:40Z), after tau_variants (fc1ad0a168)
Target inequality (A′): E_col + Σ_rows min(g(k_r) − 2, 2) + τ_crude(K) ≥ 1, with τ_crude(K) = min_{1≤t≤K} v2 C(2m,t+1),
K = total label sum (both sides). Pieces:
1. **RowGain** (easy): v2 Rn(4m, 2i, k) ≥ v2 C(4m−1, 2i) + g(k), g(k) = k + [k odd] − v2 C(4m−1, k)
   (C(μ,2i)C(2i,k) = C(μ,k)C(μ−k,2i−k), plus V1b for k odd). For even m: v2 C(4m−1, k) = v2 C(m−1, ⌊k/4⌋).
2. **DS (distinct sums)**: let 𝒫_K = {Σ_{1≤t≤K} α_t C(c,t) : α ∈ ℤ}. Closed under products (degrees add:
   C(c,k)C(c,l) = Σ_s C(s,k)C(k,s−l)C(c,s), s ∈ [max(k,l), k+l]). Σ_{c<2m} C(c,t) = C(2m, t+1). Claim: for
   f_1..f_t (t ≥ 1) with f_b ∈ 𝒫_{K_b}, Σ K_b ≤ K, 2^{τ_crude(K)} | Σ_{c : Fin t ↪ Fin (2m)} ∏ f_b(c_b).
   Proof by induction on t: Σ_{c_t ∉ {c_1..c_{t−1}}} f_t(c_t) = Σ_c f_t(c) − Σ_{b<t} f_t(c_b); the first factor is
   ≡ 0 mod 2^τ, and each subtracted term merges f_t into f_b (f_b·f_t ∈ 𝒫_{K_b+K_t}), giving t−1 functions, so IH applies.
3. **Shapes**: for fixed (h, g) and (j, j′), Σ_{ψ ∈ Adm h, φ ∈ Adm g, disjoint, |img ψ| = j, |img φ| = j′} wt h ψ · wt g φ
   = Σ_{block partitions P of supp h, Q of supp g, blocks of size 1–2, |P| = j, |Q| = j′}
     Σ_{injective blocks → columns} ∏_b ∏_{r∈b} C(c_b, label r).
   With DS: 2^{τ_crude(K)} divides it (j + j′ ≥ 1, i.e. some label is nonzero).
4. **ColBoundEven**: col_bound_gen with the extra 2^τ (dvd_sum regrouped by (j, j′) before splitting) and RowGain
   bonuses; arithmetic (A′) closes it.
5. **(A′) arithmetic**: E_col via the shifted low model (F_even(k) = Fm m′ e (k+1)) + Cap3 (e ≤ 6A + 1 for A ≥ 8 in
   the model; n-form: v2(n − t) ≤ 3t/4 + c for t ≡ 0 mod 8, t ≥ 32, c to fix) + the τ and row bonuses.
Order: DS (Sonnet, self-contained) ‖ RowGain (Sonnet) ‖ (A′) paper (me); then Shapes, ColBoundEven, assembly.

## margin_even_core_lo: findings (EliteDesk 02:40Z)
* **Single row (C2) is PROVED on paper, no weight needed:** E = 1 − a there, τ = v2 C(2m, k+1), and with N = m − 1,
  y = ⌊k/2⌋, x = ⌊y/2⌋ (so ⌊k/4⌋ = x): v2 C(4m−1,k) = v2 C(N,x), v2 C(2m−1,k) = v2 C(N,y) (Kummer; RowGain has the
  first). C2 ⟺ 2y + [k odd]·0 … reduces via C(N,y)C(y,x) = C(N,x)C(N−x,y−x) to
  v2 C(N,x) − v2 C(N,y) ≤ v2 C(y,x) ≤ log2(y+1), and then 2y ≥ v2 C(y,x) + v2(y+1) (k odd) / 2y − 1 ≥ v2 C(y,x) (k even).
* **margin_even_core_lo is FALSE without a cap:** m = 2^33 + 8 (a = 3, weight OK), one side, two rows with labels {1, 32}
  in ONE column (p = 2, j = 1): E = 3 − a = 0, gK − 2 = 0 for both labels (32 is weight-tight), τ over [1, 33] = 0
  (t = 15). Total 0. The cap excludes it (v2(m − 8) = 33 > 3·8 + 1). Mechanism: a weight-tight big label k needs
  v2 C(N, ⌊k/4⌋) ≈ k, i.e. a spike v2(m − i) ≈ 4i at some even i ≤ k/4, so the cap kills it for i ≥ 8. Spikes at
  i ∈ {2, 4, 6} only occur for a ≤ 2, where E's extra slack covers them.
* So add to margin_even_core_lo / harith_of_core_lo / permanent_ne_zero_even_of_core_lo the hypothesis
  hcapE : ∀ i, 8 ≤ i → i % 2 = 0 → i < m → v2 (m − i) ≤ 3 i + 1.
* Next: scan margin_even_core_lo WITH hcapE at adversarial m (weight-tight labels near the cap, a = 1..6) for
  multi-row shapes with big labels (K ≥ 2^{a+1} − 1, where τ can reach 0), then write the proof:
  τ ≥ 0 always; the τ = 0 regime needs K ≥ 2^{a+1} − 1, so labels are big or rows are many, and both pay.

## Reduction idea for E (EliteDesk 03:00Z)
With M = m − 1 (odd): v2(m − i) = v2(M − (i − 1)), so G(k) := F_m(k) − a = Σ_{1≤i<k} v2(m−i) = F_M(k − 1).
Then E_G := E_m + a = Σ_sides [⌊3p/2⌋ + j + F_M(j−1) − F_M(r−1)] − q − F_M(q−1), and the odd GC1 for M at
(P, J) = (p − 2, j − 1) (needs p ≥ j + 1, i.e. some column holds two rows; both sides) gives E_G ≥ 8; one side ≥ 4-ish
(parity of j matters for q). Obstacle: M's P3 (v2(M − i) ≤ 4i − 2) is NOT implied by the even weight condition (it allows
v2(M − i′) up to 4i′ + 2 + v2(i′+1)), and the all-singleton shapes (p = j) need a different shift. The alternative is a
from-scratch "shifted" GC1 for the even model (center at an even index), mirroring Coupled/CoreLow/CoreHigh.

## Q is not bounded by a constant; combine with E_G (EliteDesk 03:55Z)
Q = τ − a + Σ(gK−2) with τ = a + 1 + min_{t∈[lo,K]} [v2 C(N, ⌊t/2⌋) − v2(t+1)] (N = m − 1). So
Q ≥ max(−a, 1 − ⌊log2(K+1)⌋ + Σ(gK−2)) (using τ ≥ 0 and v2 C ≥ 0). With all labels 1 and n rows, Q can be
1 − ⌊log2(n+1)⌋ (e.g. a ≥ 3, t = 2^b − 1 ≤ n with C(N, 2^{b−1}−1) odd), so "Q ≥ −2" fails for n ≥ 7, but
E_G grows there: scratch scan (all-1 labels, n ≤ 70, a = 3..12) gives Etot ≥ 3 for every n ≥ 2.
For labels < 2^{a+2}: gK − 2 = k + k%2 − 2 exactly (no carries), so Σ(gK−2) ≥ K − 2n + #odd.
Target lemma for n ≥ 2: **E_G ≥ 1 + min(a, ⌊log2(K+1)⌋ − 1 − Σ(gK−2))**; the binding case is labels in {1,2}:
E_G ≥ ⌊log2(2n+1)⌋ when a ≥ 3 (E_G ≥ 3 suffices for a ≤ 2). Mac's even_GC1 numerics should report E_G's min vs
log2(2n+1) for n up to ~64.
