import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro T p _ _ hsum
  refine ⟨by linarith, fun x => by rw [hsum, mul_one]⟩
