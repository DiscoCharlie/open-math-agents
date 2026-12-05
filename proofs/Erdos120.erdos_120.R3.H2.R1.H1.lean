import OMAReductions.R_Erdos120_erdos_120_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R3_H2_R1.H1 := by
  intro A U hpos m
  rcases m with _ | m
  · refine ⟨∅, by simp, fun a b h1 _ _ => ?_⟩
    simp at h1
    linarith
  · exact hpos (m + 1) (Nat.succ_pos m)
