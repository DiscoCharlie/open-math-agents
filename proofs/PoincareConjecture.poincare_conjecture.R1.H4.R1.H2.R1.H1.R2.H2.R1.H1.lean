import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2_H2_R1

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2_H2_R1.H1 := by
  dsimp only [OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2_H2_R1.H1]
  intro a ha0
  exact ⟨0, fun _ => 0, fun _ _ => a, rfl, rfl, monotone_const, rfl, ha0,
    fun i hi => absurd hi (Nat.not_lt_zero i),
    fun i hi => absurd hi (Nat.not_lt_zero i),
    fun i hi => absurd hi (Nat.not_lt_zero i)⟩
