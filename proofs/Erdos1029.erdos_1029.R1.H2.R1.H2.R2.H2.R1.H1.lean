import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2_H2_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro s
  dsimp only
  refine ⟨0, 1, fun _ => ⊥, fun _ => 1, fun _ => ∅, fun _ => by norm_num, by simp,
    fun _ _ h => (Finset.notMem_empty _ h).elim, ?_, ?_⟩
  · intro _ S hS
    have hcard : S.card = 2 * (2 * s + 1) := by
      rcases hS with h | h <;> exact h.2
    have hle : S.card ≤ Fintype.card (Fin (0 * (2 * (2 * s + 1) * 2 ^ (2 * s + 1)) + 0)) :=
      Finset.card_le_univ S
    rw [Fintype.card_fin] at hle
    omega
  · simp
