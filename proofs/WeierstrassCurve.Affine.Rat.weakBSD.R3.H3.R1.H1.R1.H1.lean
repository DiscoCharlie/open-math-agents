import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H1_R1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H1_R1.H1 := by
  intro E hE
  exact (E.isElliptic_iff.mp hE).ne_zero
