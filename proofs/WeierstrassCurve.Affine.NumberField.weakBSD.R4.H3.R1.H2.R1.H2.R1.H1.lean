import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1_H2_R1.H1 := by
  intro K _ _ E hE
  exact ⟨(E.isElliptic_iff.mp hE).ne_zero, Module.finrank_pos⟩
