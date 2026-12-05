import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H2_R1

theorem OMA.solution :
    OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H2_R1.H1 := by
  intro k
  refine ⟨k, Nat.le_of_lt Nat.lt_two_pow_self, fun n e a hn hlt => ?_⟩
  have hle_exp : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow : n ^ k ≤ n ^ (2 ^ k) := Nat.pow_le_pow_right (by omega) hle_exp
  have hlt' : n ^ k * a < 2 ^ e := lt_of_le_of_lt (Nat.mul_le_mul_right a hpow) hlt
  have hn0 : (0 : ℚ) < (n : ℚ) ^ k := by positivity
  have h20 : (0 : ℚ) < (2 : ℚ) ^ e := by positivity
  rw [div_lt_div_iff₀ h20 hn0, one_mul]
  have hQ : ((n ^ k * a : ℕ) : ℚ) < ((2 ^ e : ℕ) : ℚ) := by exact_mod_cast hlt'
  push_cast at hQ
  linarith
