import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1_H2_R1.H1 := by
  intro h13 K
  obtain ⟨t, ht, hprimes, hdiv⟩ := h13 (max K 13) (le_max_right K 13)
  refine ⟨t, lt_of_le_of_lt (le_max_left K 13) ht, hprimes, fun j hj0 hjK hjnot => ?_⟩
  exact (hdiv j hj0 (lt_of_lt_of_le hjK (le_max_left K 13)) hjnot).2
