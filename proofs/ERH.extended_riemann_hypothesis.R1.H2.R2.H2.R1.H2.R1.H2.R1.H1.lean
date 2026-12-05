import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  constructor
  · intro K _ _
    exact Module.finrank_pos
  · intro L
    exact ⟨L, Nat.le_of_lt Nat.lt_two_pow_self⟩
