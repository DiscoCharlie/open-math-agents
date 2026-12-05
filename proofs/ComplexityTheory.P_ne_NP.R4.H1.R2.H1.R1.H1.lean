import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1

theorem OMA.solution :
    OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1.H1 := by
  intro n c e a hn hle
  have hn0 : (0 : ℚ) < (n : ℚ) ^ c := by positivity
  have h20 : (0 : ℚ) < (2 : ℚ) ^ e := by positivity
  rw [div_le_div_iff₀ hn0 h20, one_mul]
  have hQ : ((2 ^ e : ℕ) : ℚ) ≤ ((n ^ c * a : ℕ) : ℚ) := by exact_mod_cast hle
  push_cast at hQ
  linarith
