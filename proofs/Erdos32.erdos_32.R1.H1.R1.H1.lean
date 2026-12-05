import OMAReductions.R_Erdos32_erdos_32_R1_H1_R1

theorem OMA.solution :
    OMA.R_Erdos32_erdos_32_R1_H1_R1.H1 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨k, ?_⟩
  have hpow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_le_iff₀ hpow_pos]
  have h2 : 1 / ε < (2 : ℝ) ^ k := lt_trans hk hpow
  have h3 := (div_lt_iff₀ hε).mp h2
  linarith
