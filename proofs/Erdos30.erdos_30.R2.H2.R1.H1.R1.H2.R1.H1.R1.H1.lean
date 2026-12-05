import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro δ hδ1 hδ2
  rcases eq_or_lt_of_le hδ2 with rfl | hlt
  · left
    refine ⟨rfl, fun n => ?_⟩
    rw [Real.rpow_one]
    exact ⟨rfl, by ring⟩
  · right
    exact ⟨hδ1, hlt⟩
