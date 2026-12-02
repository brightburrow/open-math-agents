# Task (Sonnet, EliteDesk): close margin_even_core_lo_multi from an E_G bound + the Q lemma. File: EvenQ.lean (new),
# then replace the sorry body of EvenMargin.margin_even_core_lo_multi by a call (EvenMargin may import EvenQ, or
# move margin_even_core_lo_multi's proof into EvenQ and import it from EvenMargin; keep statement unchanged).

Notation: a = v2 m, n = p + p′ (p = |supp h|, p′ = |supp g|), K = Σh + Σg, F k = v2 (m.descFactorial k),
r = (p+1)/2, r′ = (p′+1)/2, q = (j+j′+1)/2, G = Σ_{supp h} gK + Σ_{supp g} gK, τ = tauCL (2m) lo K.

(EG) [Mac's, leave as ONE separate sorry theorem `EG_bound` with exactly these hypotheses: m even ≥ 1, hw2, hcapE,
 p p′ j j′ with the shape inequalities, 2 ≤ p + p′, 1 ≤ j + j′, j, j′ ≤ m]:
   q + F q + F r + F r′ + c ≤ 3p/2 + 3p′/2 + j + F j + j′ + F j′ + a,
   c := if a ≤ 2 then 3 else Nat.log 2 (2n+1) + 1.

(Q) [prove]: G + τ ≥ 2n + 1 + a − c (as ℕ: G + τ + c ≥ 2n + 1 + a). Paper proof:
 * gK m k ≥ 2 for every nonzero label (hw2; labels ≤ 4m − 1 — check how labels are bounded in this file; if a label could be
   ≥ 4m, then C(4m−1,k) = 0 and gK = k + k%2 ≥ 2 anyway).
 * a ≤ 2: G ≥ 2n, τ ≥ 0, c = 3. Done.
 * a ≥ 3 (so 8 ∣ m):
   (i) v2 C(m−1, x) = Σ_{i=1}^{x} v2(m−i) − v2(x!) (descFactorial / choose_mul_factorial), and for x < 2^a it is 0
       (v2(m−i) = v2 i for 1 ≤ i < 2^a).
   (ii) for any x ≤ m − 1: v2 C(m−1, x) ≤ 3x + 1. Proof: let d ∈ [1, x] maximize v2(m − i), e := v2(m − d). For i ≠ d,
       v2(m−i) ≤ v2|i − d| (else v2(i−d) < v2(m−i) ≤ e forces v2(m−i) = v2(i−d)), so Σ_{i≠d} v2(m−i) ≤ v2((d−1)!) +
       v2((x−d)!) ≤ v2(x!) (Nat.factorial_mul_factorial_dvd_factorial). Hence v2 C(m−1,x) ≤ e. If d ≥ 4 and even, e ≤ 3d+1
       ≤ 3x+1 (hcapE; d < m since x ≤ m−1). If d odd, e = 0. If d = 2, e = v2(m−2) = 1.
   (iii) v2 C(4m−1, k) = v2 C(m−1, k/4) (RowGain.v2_choose_four_mul_sub_one). So for k < 32: gK k − 2 = k + k%2 − 2;
       for k ≥ 32: gK k − 2 ≥ k − 2 − (3(k/4) + 1) ≥ k/4 − 3. In both cases gK k − 2 ≥ Nat.log 2 (k+1) − 1.
   (iv) Let kmax be the largest label, ℓ := Nat.log 2 (kmax+1). Then G ≥ 2n + ℓ − 1 (one row gives ℓ − 1, the rest ≥ 0),
       and K + 1 ≤ n·(kmax+1) < n·2^(ℓ+1), so Nat.log 2 (K+1) ≤ Nat.log 2 n + ℓ + 1 ... (use Nat.log monotonicity /
       Nat.lt_pow_succ_log_self); and Nat.log 2 (2n+1) = Nat.log 2 n + 1 for n ≥ 1.
   (v) τ ≥ a + 1 − Nat.log 2 (K+1) when K + 1 ≤ 2m: for t ∈ [lo, K], (t+1)·C(2m, t+1) = 2m·C(2m−1, t)
       (Nat.succ_mul_choose_eq), so v2 C(2m,t+1) ≥ a + 1 − v2(t+1) ≥ a + 1 − Nat.log 2 (K+1). If K + 1 > 2m use
       τ ≥ 0 and instead G ≥ 2n + ℓ − 1 with ℓ ≥ Nat.log 2 (2m/n) − 1 ≥ … (kmax ≥ K/n ≥ 2m/n); a ≤ Nat.log 2 m.
       Combine: G + τ + c ≥ 2n + 1 + a.
Then margin_even_core_lo_multi = EG_bound + (Q) + omega (after unfolding E_G and G − 2n).
Check: dev/kraw/check.sh EvenQ / EvenMargin (rebuild changed modules with lake build first). No new sorry besides EG_bound.
