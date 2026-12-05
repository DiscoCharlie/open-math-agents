import OMAReductions.R_Erdos92_erdos_92_variants_weak_R1_H1_R1_H1_R1

theorem OMA.solution :
    OMA.R_Erdos92_erdos_92_variants_weak_R1_H1_R1_H1_R1.H1 := by
  intro N
  exact ⟨N, Nat.le_of_lt Nat.lt_two_pow_self⟩
