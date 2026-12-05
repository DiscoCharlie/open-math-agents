import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R3_H2_R1

theorem OMA.solution :
    OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3_H2_R1.H1 := by
  intro k
  refine ⟨k, ?_⟩
  apply one_div_le_one_div_of_le (by positivity)
  have hle : (k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  linarith
