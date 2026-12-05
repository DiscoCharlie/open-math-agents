import OMAReductions.R_Erdos78_erdos_78_R1_H1_R1

theorem OMA.solution :
    OMA.R_Erdos78_erdos_78_R1_H1_R1.H1 := by
  intro D k
  rw [← Nat.cast_mul, Nat.ceil_natCast]
