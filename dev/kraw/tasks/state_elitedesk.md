# EliteDesk state (A397445), 2026-12-01 22:10Z

Branch `claude/kraw-2adic` (fork brightburrow/open-math-agents). Check one file: `dev/kraw/check.sh <File>`; full: `PATH=$HOME/.elan/bin:$PATH tools/oma.sh check <id>` (lake must be on PATH). After CoreLow edits run `lake build KrawDev.CoreLow` in .oma/formal-conjectures (stale oleans).

## Done (all tools/oma.sh check ACCEPTED)
- PR #164013 (reduction R1.H1.R1.H1.R1) open upstream.
- Batch 1 (auto-filed by ~/.local/libexec/oma-pr-watch when #164013 merges): proofs/…R1.H1.R1.H1.R1.H1 (2^a−4) + reductions/…R1.H3.R1.
- Batch 2 (after batch 1 merges, file manually): reductions …H3.R1.H1.R1, …H3.R1.H2.R1 (Mac's), proof …H3.R1.H1.R1.H1 (weight + Cap, now via hcap7).
- Batch 3: reduction …H3.R1.H1.R1.H2.R1 (H1 Cap for t≥28 / H2 Cap fails at some t≥28) + proof …H2.R1.H1. Commit 146c628994. Copies in /tmp/claude-1000/sub.
- KrawDev sorry-free; chain takes hcap7 (cap for odd i ≥ 7) + _s2 small-index lemmas.

## Open / parked
- …H3.R1.H1.R1.H2.R1.H2 (Cap fails at t≥28): double spikes, per-term method provably fails.
- …H3.R1.H2 (weight fails), R1.H1.R1.H1.R1.H2 (n≡4 mod 32): exact buckets only rescue v2(m−1)=3. Parked (owner informed).
- R1.H2 (n≡1 mod 4): untouched.

## Current: n ≡ 0 mod 8 (step R1.H1.R1.H2, m even, a = v2 m)
Plan: dev/kraw/tasks/m_even_plan.md. Mac numbers: scans/m_even_out.txt, m_even_checks_out.txt, m_even_cap_out.txt.
- Leading term exactly V. Per-term E = E₁ − a (F(k) = a + F₁(k−1)).
- E₁ ≥ 1 needs weight + cap v2(n−t) ≤ 3t/4+3 for t≡0 mod 8, t≥32 (i even ≥ 8); 0 extra exceptions < 10^7.
  Even weight failure: v2(m−i) ≥ 4i−1+v2(i) (9,784 n < 10^7).
- Lemma B (exact column shape sums, Möbius over coincident columns, Σ_c C(c,t) = C(2m,t+1)): gain ≥ a − 2 per shape;
  combined Etot ≥ 1 in all scans.
- NEXT (me, Opus): paper proof of Lemma B + how E₁'s slack covers the −2; then Lean plan split into Sonnet tasks.
- Proposed reduction for R1.H1.R1.H2: H1 = weight + cap(t≥32) [prove], H2 = rest.

## Rules
Usage-saving: Sonnet subagents for scans/Lean filling, Haiku for checks/git; specs in dev/kraw/tasks/*.md, short relays; compact at breakpoints.
