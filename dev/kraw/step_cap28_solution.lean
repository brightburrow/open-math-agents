theorem OMA.solution : OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n h8 _ _ hw _ hc
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
  exact KrawDev.permanent_ne_zero_gen m (by omega) hw (KrawDev.hcap7_of_cap28 m hc)
