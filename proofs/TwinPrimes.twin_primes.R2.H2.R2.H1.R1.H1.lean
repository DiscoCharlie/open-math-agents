import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1

theorem OMA.solution :
    OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1.H1 := by
  constructor
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    refine ⟨k, ?_⟩
    have hpow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [div_le_iff₀ hpow_pos]
    have h2 : 1 / ε < (2 : ℝ) ^ k := lt_trans hk hpow
    have h3 := (div_lt_iff₀ hε).mp h2
    linarith
  · exact Real.log_pos (by norm_num)
