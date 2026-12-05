import OMAReductions.R_Erdos78_erdos_78_R3_H1_R1

theorem OMA.solution :
    OMA.R_Erdos78_erdos_78_R3_H1_R1.H1 := by
  intro C hC
  exact_mod_cast (by omega : 0 < C)
