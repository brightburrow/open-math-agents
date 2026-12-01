theorem OMA.solution : OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro n h8 h32 _ hw hnt
  exfalso
  push_neg at hw
  obtain ⟨l, hl1, hln, hf⟩ := hw
  exact hnt (KrawDev.dvd_of_weight_fails n l h8 h32 hl1 hln (by omega))
