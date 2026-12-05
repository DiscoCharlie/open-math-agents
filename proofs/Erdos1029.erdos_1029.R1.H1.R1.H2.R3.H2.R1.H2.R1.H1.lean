import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1_H2_R1

open SimpleGraph Finset

theorem OMA.solution :
    OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1_H2_R1.H1]
  refine ⟨1, fun s hs _ => Or.inl ?_⟩
  refine ⟨⊥, fun S hclq => ?_⟩
  rcases hclq with h | h
  · have hc := h.2
    have hle : S.card ≤ 0 := by simpa using Finset.card_le_univ S
    omega
  · have hc := h.2
    have hle : S.card ≤ 0 := by simpa using Finset.card_le_univ S
    omega
