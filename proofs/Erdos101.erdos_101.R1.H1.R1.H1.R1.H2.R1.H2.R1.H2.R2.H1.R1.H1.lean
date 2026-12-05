import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro β hβ
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / β)
  refine ⟨m, ?_⟩
  have hpow : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ hpow_pos]
  have h2 : 1 / β < (2 : ℝ) ^ m := lt_trans hm hpow
  have h3 := (div_lt_iff₀ hβ).mp h2
  linarith
