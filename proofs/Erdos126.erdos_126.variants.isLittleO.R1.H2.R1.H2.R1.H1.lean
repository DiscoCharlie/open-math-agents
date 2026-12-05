import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1_H2_R1.H1 := by
  intro m _
  exact ⟨m, Nat.le_of_lt Nat.lt_two_pow_self⟩
