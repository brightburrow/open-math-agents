# A strengthened hypothesis P3′ that saves GC1

**Proposal (on n):** for `n ≡ 4 (mod 8)`, `n % 32 ≠ 4`:

    Cap n :=  ∀ t, t % 8 = 4 → 12 ≤ t → t < n → v₂(n − t) ≤ 3t/4 + 3

Equivalently, with `n = 4m`, `t = 4i` (i odd ≥ 3): `v₂(m − i) ≤ 3i + 1`; together with `n % 32 ≠ 4`
(`v₂(m − 1) ≤ 2`) this is **P3′: v₂(m − i) ≤ min(4i − 2, 3i + 1)** for all odd `i`.

* **Implies the weight condition** (so `Rn_dvd_gen`/row side still applies): by WF2 the weight
  condition fails iff some `t ≡ 4 (mod 8)`, `12 ≤ t < n` has `v₂(n − t) ≥ t + 1`, and
  `3t/4 + 3 < t + 1` for `t > 8`.
* **Why it works:** in the GC1 model the only failing regime is `core_high_lo` with a secondary spike
  at a small odd index `2s*+1` (height `V`) under a primary spike `e` at `i* = 2A+1`. The deficit
  needs primary slack `G = 4i* − 2 − e ≥ G_needed(s*, V)` (A-free model, `gneeded.py`):
  under P3 at the cap `V = 8s*+2`: `G_needed = 0, 0, 3, 6, –, 14, 18, 21` (s* = 0..7), first
  positive at `V ≥ 16` (s* = 2), `V ≥ 21` (s* = 3), …; negative-index spikes (`A + x = 2^k`) need 0.
  A spike of height `V` forces `A ≥ 2^(V−1)`, i.e. `i* ≥ 2^V`, and under the cap `e ≤ 3i* + 1`,
  so `G ≥ i* − 3 ≥ 2^V − 2`, astronomically more than needed (`G_needed ≤ 9` at the 3i+1 cap for
  s* ≤ 7). Direct exact-model check (s* = 1..3, two multipliers, e ∈ {6A+4, 6A+1, 40, 25}):
  min RHS − LHS ≥ 1025. Small A: unchanged from the P3 scans (a stronger cap only removes cases).
  Any uniform `v₂(m−i) ≤ c·i + d` with `c < 4` works by the same argument; `4i − 2 − const` does
  not (G_needed grows like `0.4·log₂ i*`).
* **Cost below 10⁷:** of 937,480 `n ≡ 12, 20, 28 (mod 32)` (`n + 4` not a power of 2), the weight
  condition holds for 936,256; Cap additionally excludes **15** (all from `i = 5`,
  `v₂(m − 5) ∈ {17, 18}`): 524308, 1048596, 1572884, 2621460, 3145748, 3670036, 4718612, 5242900,
  5767188, 6815764, 7340052, 7864340, …

Suggested split of H3.R1.H1 (weight holds): **H1′ = Cap n** (general theorem with P3′), **H2′ =**
weight holds but some `t` has `3t/4 + 3 < v₂(n − t) ≤ t`.
