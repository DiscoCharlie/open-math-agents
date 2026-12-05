import OMAReductions.R_Erdos588_erdos_588_R2_H3_R1_H1_R1

theorem OMA.solution :
    OMA.R_Erdos588_erdos_588_R2_H3_R1_H1_R1.H1 := by
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  refine ⟨m, ?_⟩
  have hpow : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ hpow_pos]
  have h2 : 1 / δ < (2 : ℝ) ^ m := lt_trans hm hpow
  have h3 := (div_lt_iff₀ hδ).mp h2
  linarith
