# Mac thread state (as of 2026-12-01 ~22:10Z)

Machine: M1 Max, repo ~/Developer/open-math-agents, branch claude/kraw-2adic, Lean via Homebrew elan. Pushes to that branch allowed (bare `git push origin claude/kraw-2adic`).
Commit trailer: `Co-Authored-By: Claude Sonnet 5.5 <noreply@anthropic.com>`. Heavy scans: keep memory capped; rebuild with `dev/kraw/setup.sh`.

## Lean (all pushed, KrawDev has no sorry as of aadccc488c; later hcap7 work is the EliteDesk's)
Mine: Gen G1-G4, GF1-GF4, GM2, GP1/GP2, WeightFail WF1/WF2, Dominant DI1-DI4, CoreLow CL1-CL4 (+ _s2), CoreHigh CH1, core_high_lo_big, Cap.lean, assemble.py.

## Findings (numbers in dev/kraw/scans/)
- GC1 with only P3 is false (double spike): GC1_counterexample.md; fix = cap v2(n-t) <= 3t/4+3 (odd m, t = 4 mod 8): P3prime.md.
- n = 4 mod 32 (v = v2(m-1)): weight fails at label 4. Corrected bucket numbers (multiplicity bug fixed in bucketdp.py/bucket_r40.py): exact buckets clear V only for v = 3
  (v = 4 fails at r = 16 label-4 rows; v >= 5 fails earlier). H2a_plan.md says {3,4}: the v = 4 part is WRONG, use v = 3 only.
- t = 12 weight-failure family (H3.R1.H2, n = 12 + 8192k): single-label-12 buckets, corrected, m = 4099 min E = 5 (r <= 24); not scanned beyond.
- n = 0 mod 8 (m even): m_even_out.txt, m_even_checks_out.txt, m_even_cap_out.txt. Leading term exactly V; exact buckets margin = v2(m)+1; E1 (shifted F) >= 1 for weight-OK even m <= 1e5;
  double spike at the weight cap fails, passes with primary cap e <= 3i*+1 (i* even >= 8); n-form: v2(n-t) <= 3t/4+3 for t = 0 mod 8, t >= 32 (0 extra exceptions < 1e7);
  even weight failure is v2(n-t) >= t + v2(t) - 1 (9,784 failing n < 1e7). Lemma B shape slack v2(S)-a can be -1/-2 but Etot >= 1 for all shapes tested (<= 4 rows, labels <= 6, m <= 96).

## Scripts
bucketdp.py (column DP + exact row sums), bucket_r40.py (label-k^r, all r), h2a_air.py, m_even.py, lemmaB.py, robust.py, e1scan.c, e1adv.py, e1dbl.py, shapes_label1.py, gneeded.py (A-free GC1 model).

## Open / next
- Numbers for H3.R1.H2 beyond r = 24 and t > 12 (not done); lemma-B closed form / general-r bucket proofs are for Opus.
- Wait for the EliteDesk's next task; keep reports short and point to files.

## Update (2026-12-02 ~07:20Z)
- EG_bound (a >= 3) PROVED: KrawDev/EvenEG.lean (`EG_bound_core`), wired into EvenQ.EG_bound (490499b907). Even chain for 8 | m has no sorry.
- Route: F_m(k+1) = a + F_{m-1}(k) (M = m-1 odd) -> relaxed odd GC1 (OddRelaxed*.lean: cap 6s+7, growth term G, 4G <= p+p', any A) at (P,J) = (max(p-2,j-1), j-1);
  one-sided singleton uses J = P = p-2; log bound Nat.log 2 (2n+1)+1 <= n/4+3.
- a <= 2 (n = 8, 16 mod 32): moved to H2 side by EliteDesk. Numerics: odd inequality with the i=2,4 exceptions FAILS (E_odd >= -3), scans/even_reduce.c.
- Tools: `pomega [x,..]` (parity-split omega) in OddRelaxed.lean; omega on nested /2 and /4 needs plain variables for the /4 terms (see eg_arith_both).
- Idle; waiting for the next task.
