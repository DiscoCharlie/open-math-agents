import OMAReductions.R_Erdos159_erdos_159_R2_H1_R1

theorem OMA.solution :
    OMA.R_Erdos159_erdos_159_R2_H1_R1.H1 := by
  intro ε A n m hε0 hε1 hA hn hmn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hrpow : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (2 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  rw [Real.rpow_one] at hrpow
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (2 - ε) := by linarith
  calc (m : ℝ) ≤ (n : ℝ) := hmnR
    _ ≤ (n : ℝ) ^ (2 - ε) := hrpow
    _ = 1 * (n : ℝ) ^ (2 - ε) := (one_mul _).symm
    _ ≤ A * (n : ℝ) ^ (2 - ε) := mul_le_mul_of_nonneg_right hA h0
