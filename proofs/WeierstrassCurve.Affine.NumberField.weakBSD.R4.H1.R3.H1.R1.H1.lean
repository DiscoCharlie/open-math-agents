import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3_H1_R1

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3_H1_R1.H1 := by
  intro E hE
  exact (E.isElliptic_iff.mp hE).ne_zero
