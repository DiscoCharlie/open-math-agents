import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro K _ _ hdeg hncm
  refine ⟨by omega, ?_⟩
  by_contra hall
  push_neg at hall
  apply hncm
  intro x
  refine ⟨x, fun φ => ?_⟩
  exact (Complex.conj_eq_iff_im.mpr (hall φ x)).symm
