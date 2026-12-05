import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3_H3_R1

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3_H3_R1.H1 := by
  intro K _ _ E hE
  exact ⟨hE.isUnit.ne_zero, Module.finrank_pos⟩
