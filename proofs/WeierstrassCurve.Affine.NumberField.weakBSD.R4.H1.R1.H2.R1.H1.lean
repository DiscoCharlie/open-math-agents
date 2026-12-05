import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R1.H1 := by
  intro K _ _ E _ hdeg
  exact ⟨((E.isElliptic_iff.mp ‹E.IsElliptic›).ne_zero), hdeg⟩
