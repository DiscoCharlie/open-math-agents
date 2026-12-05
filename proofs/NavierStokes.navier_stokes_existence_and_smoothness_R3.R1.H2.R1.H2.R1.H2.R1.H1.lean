import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1

open Set MeasureTheory

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro T v _ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
  refine ⟨max C₁ C₂, fun t ht => ?_⟩
  by_cases hle : t ≤ 1
  · exact le_trans (hC₁ t ⟨ht.1, hle⟩) (ENNReal.ofReal_le_ofReal (le_max_left C₁ C₂))
  · exact le_trans (hC₂ t ⟨le_of_not_ge hle, ht.2⟩) (ENNReal.ofReal_le_ofReal (le_max_right C₁ C₂))
