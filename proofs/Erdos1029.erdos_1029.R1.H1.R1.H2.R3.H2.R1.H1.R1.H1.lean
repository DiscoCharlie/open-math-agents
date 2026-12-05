import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1_H1_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1_H1_R1.H1 := by
  intro N
  refine ⟨max N 1, le_max_left N 1, ⊥, fun S hS => ?_⟩
  have hcard0 : S.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x; have := x.isLt; simp at this
  have hpos : 0 < 2 * (2 * max N 1) := by
    have : 1 ≤ max N 1 := le_max_right N 1
    omega
  rcases hS with h | h
  · have := h.2; omega
  · have := h.2; omega
