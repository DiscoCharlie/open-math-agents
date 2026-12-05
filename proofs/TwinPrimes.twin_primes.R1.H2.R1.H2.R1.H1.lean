import OMAReductions.R_TwinPrimes_twin_primes_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_TwinPrimes_twin_primes_R1_H2_R1_H2_R1.H1 := by
  intro r hr M N hMN h2N
  have h1N : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos h1N
  refine ⟨max_le hMN h2N, hlog, ?_⟩
  rw [Real.log_rpow (by linarith)]
  exact mul_pos hr hlog
