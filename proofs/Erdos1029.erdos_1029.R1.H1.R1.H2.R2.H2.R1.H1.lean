import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R2_H2_R1

open SimpleGraph Finset

theorem OMA.solution :
    OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R2_H2_R1.H1 := by
  refine ⟨1, fun s hs => ?_⟩
  dsimp only
  refine ⟨0, 1, fun _ => ⊥, fun _ => 1, fun _ => ∅, fun _ => zero_le_one, ?_, ?_, ?_, ?_⟩
  · simp
  · intro _ S hS; simp at hS
  · intro _ S hclq
    rcases hclq with h | h
    · have hc := h.2
      have hle : S.card ≤ 0 := by simpa using Finset.card_le_univ S
      omega
    · have hc := h.2
      have hle : S.card ≤ 0 := by simpa using Finset.card_le_univ S
      omega
  · simp
