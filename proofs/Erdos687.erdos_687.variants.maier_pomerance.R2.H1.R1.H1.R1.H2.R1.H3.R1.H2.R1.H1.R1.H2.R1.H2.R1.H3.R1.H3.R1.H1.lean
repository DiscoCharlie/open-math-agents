import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro x hx
  rcases exists_nat_gt x⁻¹ with ⟨k, hk⟩
  have hle : (1 : ℝ) / (2 : ℝ) ^ k ≤ x := by
    have hpow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    have hlt : x⁻¹ < (2 : ℝ) ^ k := lt_trans hk hpow
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hlt.le hx.le
    rwa [mul_inv_cancel₀ hx.ne'] at this
  exact ⟨k, hle, fun z hz => Real.rpow_le_rpow_of_exponent_le hz hle⟩
