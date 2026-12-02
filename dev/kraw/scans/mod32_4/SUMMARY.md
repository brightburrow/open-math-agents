# n ≡ 4 (mod 32): where the current argument works and breaks (exact scan)

Scan: `scan4.c` (exact integers; 2-adic bucket arithmetic mod 2^128 with precision tracking), all n = 36, 68, … ≤ 33,554,404
(1,048,575 values) for the cheap quantities; exact label-k^r buckets (r ≤ 40) for every n ≤ 65,508 (2,048 values).
Aggregation: `summarize.py` (output `summary_raw.txt`, per-n failing quantities `fail_list.tsv` for all 4,096 n ≤ 131,072),
bucket reference check against `bucket_r40.py` (m = 17, 25, 33 agree exactly), first failing r: `first_fail.py`.
Notation: n = 4m, m ≡ 1 (mod 8), V := v₂(n−4) = v₂(m−1) + 2 ≥ 5; g(k) = k + [k odd] − v₂ C(n−1,k) (min row gain of label k);
the weight condition v₂ C(n−1,l) + 2 ≤ l + (l mod 2) ∀ l is exactly "g(k) ≥ 2 ∀ k".

## Everything is a function of V = v₂(n−4) (the classes mod 64/128/256 are just V = 5 | 6 | 7 | 8 | ≥ 9)
| n mod 256 | V | count ≤ 2^25 |
|---|---|---|
| 36, 100, 164, 228 (= 36 mod 64) | 5 | 524,288 |
| 68, 196 (= 4 mod 64, 68 mod 128) | 6 | 262,144 |
| 132 (= 4 mod 128, 132 mod 256) | 7 | 131,072 |
| 4 (mod 256), V = 8 / ≥ 9 | 8 / ≥ 9 | 65,536 / 65,535 |

* **Weight condition fails for every n in the class** (0 of 1,048,575 satisfy it), always at label 4 first: g(4) = 6 − V
  (v₂ C(n−1,4) = V − 2), deficit 2 − g(4) = V − 4. More labels fail as V grows: V = 7, 8: labels 4,5,6 (deficits V−4, V−6, V−6);
  V ≥ 9 also 7, 8, … (e.g. V = 9: 4:5 5:3 6:3 7:1). Full sets: `summary_raw.txt`, per n in `fail_list.tsv`.
* **Cap v₂(n−t) ≤ 3t/4 + 3 (t ≡ 4 mod 8, 28 ≤ t < n) holds for every n in the class** (0 failures ≤ 2^25).
* **Per-term (crude) route** (Ecol + (p+p′)(g_min − 2) ≥ 1 over windows j, j′ ≤ 60): **fails for every n** (g_min ≤ 1 always).
  So the existing odd-m argument works for no n of the class; the extended argument must use exact buckets.
* **Exact label-4^r buckets (min over r ≤ 40 of E(r); need E ≥ 1)** — E(r) depends only on V (identical for all multipliers):
  | V | first r with E(r) < 1 | min E (at r) |
  |---|---|---|
  | 5 (n ≡ 36 mod 64) | none (all 1,024 n ≤ 65,508) | 6 at r = 2 (E(1..12) = 8 6 8 6 9 7 11 7 16 13 20 16 for m = 9) |
  | 6 | r = 8 (E = 0) | −1 at r = 16 |
  | 7 | r = 4 (E = 0) | −33 at r = 32 (≤ −47 at r = 48) |
  | 8 | r = 4 (E = −3) | −95 at r = 48 |
  | 9, 10, 11 | r = 3 (E = 0, −2, −4) | ≤ −142, −189, −236 at r = 48 |
  Other deficient labels: V = 7: labels 5, 6 have min E = 6 at r = 4 (fine); V = 8: labels 5, 6 fail (E = −2 at r = 32);
  V ≥ 9: labels 4–10, 12 fail, 11, 13, 14 pass (E ≥ 12).
  (E(1) = V + 3, E(2) = 6 for all V ≥ 5 in the table.)

## Verdict
The argument (row gains + exact column sums for single-label buckets) is **clean only for V = 5, i.e. n ≡ 36 (mod 64)**
(all 1,024 tested, margin ≥ 6, no mixed multisets scanned here; `h2a_air_out.txt` has mixed ones for m = 9, 17, 25, 49, 81).
It breaks for every n with V ≥ 6 (n ≡ 4 mod 64) already inside the label-4^r family: V = 6 at r = 8 (n = 68, 196, …), V = 7, 8 at r = 4,
V ≥ 9 at r = 3. Cap is never the obstruction here; the obstruction is the weight deficit V − 4 at label 4 (plus 5, 6, … for V ≥ 7).
Caveat: buckets only cover multisets {k^r} with one deficient label k; E ≥ 1 for these is necessary, not sufficient.
