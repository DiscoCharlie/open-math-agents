import OMAReductions.R_Erdos10_erdos_10_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos10_erdos_10_R1_H2_R1_H2_R1.H1 := by
  intro m p S hp hp3 heq
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  omega
