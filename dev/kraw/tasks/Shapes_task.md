# Mac task (Sonnet): Lean lemma Shapes, file dev/kraw/KrawDev/Shapes.lean
Imports KrawDev.DistinctSum, KrawDev.ColumnRegroup (Adm, img, wt, supp from Defs). No sorry / native_decide.

Goal (statement may be adjusted for convenience, keep the content):
theorem shape_sum_dvd (m : ℕ) (h g : Fin (2 * m) → ℕ) (j j' : ℕ) (hjj : 1 ≤ j + j') :
    (2 : ℤ) ^ tauC (2 * m) (∑ i, h i + ∑ i, g i) ∣
      ∑ ψ ∈ (Adm h).filter (fun ψ => (img ψ).card = j),
        ∑ φ ∈ (Adm g).filter (fun φ => (img φ).card = j' ∧ Disjoint (img ψ) (img φ)),
          wt h ψ * wt g φ

Route: fiber (ψ, φ) by the "shape" = the pair of partitions of supp h / supp g into the fibers of ψ / φ
(blocks of size 1–2). For a fixed shape with j + j' blocks, the map (ψ, φ) ↦ (column of each block) is a bijection
onto injective tuples (injTuples (2m) (j + j')) after fixing an order of the blocks; wt h ψ · wt g φ =
∏_blocks f_b(c_b) with f_b(c) = ∏_{rows r in b} C(c, label r) ∈ IV (Σ labels in b), labels ≥ 1, so Ks b ≥ 1 and
Σ Ks = K. Then distinct_sum_dvd per shape and dvd_sum over shapes.
Easier alternative if the shape bijection is painful: prove a row-level version of distinct_sum_dvd directly by induction
on the number of labelled rows (assign rows one at a time: a new row either opens a new column, an IV factor summed over
unused columns, or joins an existing single column, a merge), mirroring sum_peel/mergeF. Your choice; report which.
Report the final statement(s).
