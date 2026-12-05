import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_one_hundred_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro ε hε
    rcases exists_nat_gt ε⁻¹ with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    have hlt : ε⁻¹ < (2 : ℝ) ^ k := lt_trans hk hpow
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hlt.le hε.le
    rwa [mul_inv_cancel₀ hε.ne'] at this
  · intro T hT
    have hlog : 0 < Real.log T := Real.log_pos (by linarith)
    exact div_pos hlog (by positivity)
