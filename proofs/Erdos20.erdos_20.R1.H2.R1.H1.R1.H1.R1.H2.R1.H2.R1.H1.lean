import OMAReductions.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m L u v A0 A1 A2 A3 hx
  by_contra hL0
  have hLeq : L = 0 := by omega
  subst hLeq
  have h0 := hx (fun _ => ⟨0, by positivity⟩)
  simp only [and_self, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty] at h0
  exact one_ne_zero h0
