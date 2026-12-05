import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro X hX
    apply Real.log_pos
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hX3 : Real.exp 1 < (X : ℝ) := lt_trans he3 (by exact_mod_cast (by omega : 3 < X))
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hX3
  · intro a b hb hab
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    rw [div_lt_div_iff₀ hb_pos (by norm_num)]
    have hcast : (2 : ℝ) * (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    linarith
