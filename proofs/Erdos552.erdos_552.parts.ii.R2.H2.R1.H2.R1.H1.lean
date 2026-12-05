import OMAReductions.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1.H1 := by
  intro k
  exact ⟨k, Nat.le_of_lt Nat.lt_two_pow_self⟩
