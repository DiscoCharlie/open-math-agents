import OMAReductions.R_Erdos104_erdos_104_R2_H3_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R2_H3_R2_H2_R1.H1 := by
  intro η P C hη hC3
  constructor
  · rintro ⟨c, hc⟩
    exact le_trans (hC3 c hc) (Finset.card_filter_le _ _)
  · intro hC0
    rw [hC0, Finset.card_empty, Nat.cast_zero]
    positivity
