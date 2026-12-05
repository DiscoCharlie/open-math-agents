import OMAReductions.R_TwinPrimes_twin_primes_R2_H3_R1_H2_R1

theorem OMA.solution :
    OMA.R_TwinPrimes_twin_primes_R2_H3_R1_H2_R1.H1 := by
  constructor
  · intro k; positivity
  · intro X hX
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have h10 : Real.exp 10 < (X : ℝ) := by
      have h1 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      have h2 : (Real.exp 1) ^ 10 < (3 : ℝ) ^ 10 := pow_lt_pow_left₀ hexp1 hexp1_pos.le (by norm_num)
      have h3 : (3 : ℝ) ^ 10 = 59049 := by norm_num
      have h4 : (59049 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have hlog_gt10 : (10 : ℝ) < Real.log (X : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < X))]
      exact h10
    exact Real.log_pos (by linarith)
