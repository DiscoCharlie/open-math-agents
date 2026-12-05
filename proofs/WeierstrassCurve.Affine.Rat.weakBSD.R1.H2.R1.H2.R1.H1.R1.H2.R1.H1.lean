import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  constructor
  · intro E hE
    exact hE.isUnit.ne_zero
  · intro g
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hg : g 1 = 0
        · exact Or.inr ⟨hg, h⟩
        · exact Or.inl hg
