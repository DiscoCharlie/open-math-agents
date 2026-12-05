import OMAReductions.R_Erdos604_erdos_604_variants_average_R1_H1_R1

theorem OMA.solution :
    OMA.R_Erdos604_erdos_604_variants_average_R1_H1_R1.H1 := by
  intro K hK
  exact_mod_cast (by omega : 0 < K)
