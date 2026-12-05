import OMAReductions.R_Erdos661_erdos_661_R1_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos661_erdos_661_R1_H1_R1_H2_R1.H1 := by
  intro k _
  exact ⟨k, Nat.le_of_lt Nat.lt_two_pow_self⟩
