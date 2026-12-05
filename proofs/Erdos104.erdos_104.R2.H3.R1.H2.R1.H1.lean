import OMAReductions.R_Erdos104_erdos_104_R2_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R2_H3_R1_H2_R1.H1 := by
  intro K δ hK hδ P C hC
  have hC0 : C = ∅ := by
    ext c
    simp only [Finset.notMem_empty, iff_false]
    intro hc
    have h := hC c hc
    omega
  rw [hC0, Finset.card_empty, Nat.cast_zero]
  positivity
