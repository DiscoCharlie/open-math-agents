import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H2_R1

open Set

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  constructor
  · intro C
    refine ⟨⌈C⌉₊, ?_⟩
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil C)
  · intro T _hT t ⟨ht0, htT⟩
    by_cases hle : t ≤ 1
    · exact Or.inl ⟨ht0, hle⟩
    · exact Or.inr ⟨lt_of_not_ge hle, htT⟩
