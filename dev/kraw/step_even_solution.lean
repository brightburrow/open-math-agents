theorem OMA.solution : OMA.R_oeis_a397445_R1_H1_R1_H2_R1.H1 := by
  intro n hn h32 _ hw hc
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
  exact KrawDev.permanent_ne_zero_even_of_core_lo m (by omega) (by omega) (KrawDev.ha3_of_mod32 m h32 (by omega)) hw (KrawDev.hcapE_of_cap16 m hc)
