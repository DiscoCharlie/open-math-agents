import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

open WeierstrassCurve

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro E hE N hN
  refine ⟨hE.isUnit.ne_zero, Nat.one_le_iff_ne_zero.mpr hN.out, ?_⟩
  by_cases h0 : E.j = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : E.j = 1728
    · exact Or.inl (Or.inr h1)
    · exact Or.inr ⟨h0, h1⟩
