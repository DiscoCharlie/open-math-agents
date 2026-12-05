import OMAReductions.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1_H1_R1

theorem OMA.solution :
    OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1_H1_R1.H1 := by
  intro q δ hq1 hq2 hδ1 hδ2
  rcases exists_nat_gt δ⁻¹ with ⟨m, hm⟩
  refine ⟨m + 1, Nat.succ_le_succ (Nat.zero_le _), ?_, ?_, ?_⟩
  · have hpow : (m : ℚ) < (2 : ℚ) ^ (m + 1) := by
      have h1 : m < 2 ^ m := Nat.lt_two_pow_self (n := m)
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      exact_mod_cast lt_of_lt_of_le h1 h2
    have hlt : δ⁻¹ < (2 : ℚ) ^ (m + 1) := lt_trans hm hpow
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hlt.le hδ1.le
    rwa [mul_inv_cancel₀ hδ1.ne'] at this
  · have hpow : (m : ℚ) < (2 : ℚ) ^ (m + 1) := by
      have h1 : m < 2 ^ m := Nat.lt_two_pow_self (n := m)
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      exact_mod_cast lt_of_lt_of_le h1 h2
    have hlt : δ⁻¹ < (2 : ℚ) ^ (m + 1) := lt_trans hm hpow
    have hle : (1 : ℚ) / (2 : ℚ) ^ (m + 1) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hlt.le hδ1.le
      rwa [mul_inv_cancel₀ hδ1.ne'] at this
    exact le_trans hle hδ2
  · intro T hT
    have hpow : (m : ℚ) < (2 : ℚ) ^ (m + 1) := by
      have h1 : m < 2 ^ m := Nat.lt_two_pow_self (n := m)
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      exact_mod_cast lt_of_lt_of_le h1 h2
    have hlt : δ⁻¹ < (2 : ℚ) ^ (m + 1) := lt_trans hm hpow
    have hle_q : (1 : ℚ) / (2 : ℚ) ^ (m + 1) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hlt.le hδ1.le
      rwa [mul_inv_cancel₀ hδ1.ne'] at this
    have hle_r : (((1 : ℚ) / (2 : ℚ) ^ (m + 1) : ℚ) : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hle_q
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
