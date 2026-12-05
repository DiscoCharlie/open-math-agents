import OMAReductions.R_Erdos20_erdos_20_R1_H2_R2_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro L
  exact ⟨L, Nat.le_of_lt Nat.lt_two_pow_self⟩
