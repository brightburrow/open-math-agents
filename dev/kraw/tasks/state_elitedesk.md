# EliteDesk state (A397445), 2026-12-02 15:45Z

Branch `claude/kraw-2adic`. Single-file check: `dev/kraw/check.sh <File>`. Full check:
`PATH=$HOME/.elan/bin:$PATH tools/oma.sh check <id>`. Run heavy jobs as systemd-run units, never in the session.
Big assembled proofs (≥ 3k lines) go to the Mac (64 GB): the even proof peaked at 19.9 GB.
**Site checker limit: 6 GB RAM per check (no swap), 3400 s** (tools/batch_check.sh, CHECK_MEM=6G). Measure every
proof against it before filing.

## Filed / ready (all tools/oma.sh check ACCEPTED locally)
| id | kind | status |
|---|---|---|
| R1.H1.R1.H1.R1 | reduction | PR #164013 open |
| R1.H1.R1.H1.R1.H1 (2^a−4) + R1.H1.R1.H1.R1.H3.R1 | proof + reduction | batch 1, auto-filed by oma-pr-watch when #164013 merges |
| H3.R1.H1.R1, H3.R1.H2.R1, H3.R1.H1.R1.H1 (odd m, weight + Cap) | 2 red + proof | batch 2 after batch 1 |
| H3.R1.H1.R1.H2.R1 + its H1 (Cap for t ≥ 28) | red + proof | batch 3 |
| R1.H1.R1.H2.R1 (32 ∣ n split) | reduction | parent on main; files on owner's per-PR OK |
| R1.H1.R1.H2.R1.H1 (32 ∣ n, weight + cap t ≥ 16) | proof, 5.6k lines | ACCEPTED on Mac; after the split merges; memory vs 6 GB? |

(Ids omit the `oeis-a397445.` prefix.)

## Open
* n ≡ 4 mod 32 (R1.H1.R1.H1.R1.H2): brief in dev/kraw/tasks/brief_n4mod32.md.
* n ≡ 8, 16 mod 32 and weight/cap failures (R1.H1.R1.H2.R1.H2); odd weight fails (H3.R1.H2); double spikes (…H2.R1.H2);
  n ≡ 1 mod 4 (R1.H2).

## Dead ends and counterexamples
* Decoupled GP3 bound: false (p = 259, j = 256, p′ = j′ = 3).
* Odd GC1 under P3 / weight only: false, double spike A = 131074 gives −3, growing with A. Needs a cap.
* CL4 without a cap: false (s0 = 2 + 2^17, K = 8 s0 + 2 gives −3).
* n ≡ 4 mod 32 termwise: label 4 is always deficient (g = 4 − v2(m−1)). Exact per-multiset buckets rescue only
  v2(m−1) = 3 (fails at v = 4, r = 16 rows).
* Even m, crude τ over [1, K]: false (m = 130, label 8). Uses lo = min label.
* Even margin without a cap: false (m = 2^33 + 8; labels {1, 32}). With the cap from i = 8 only: false (m = 65540, spike
  at i = 4). The cap starts at i = 4.
* Even route for v2(m) ≤ 2: not an instance of the relaxed odd model (min −3). Excluded via 32 ∣ n.
* Q ≥ −2 as a constant: false for many label-1 rows. Combined with E_G ≥ ⌊log2(2n+1)⌋ + 1 instead.
* Kernel OOM: lean on assembled proofs ~12–20 GB killed the Claude session twice on the EliteDesk (15.7 GB).

## 6 GB site cap (2026-12-02 16:00Z)
Batches 1–3 proofs pass under MemoryMax=6G (5.08 / 5.09 / 5.31 GB). The even proof R1.H1.R1.H2.R1.H1 is OOM-killed.
Per-module peaks (`lake env lean`, EliteDesk; the Mathlib baseline is ~5.1 GB): scans/module_mem_elitedesk.txt.
OddRelaxed 10.4 GB (112 s) and OddRelaxedHigh 11.0 GB (144 s) are the culprits, then EvenEG 7.0 GB. All others ≤ 6.0 GB.
Likely cause: the expanded parity case splits (rcases chains, 2^k branches each running omega). Mac is slimming.
