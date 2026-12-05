import OMAReductions.R_Erdos30_erdos_30_R1_H1_R2_H1_R1

theorem OMA.solution :
    OMA.R_Erdos30_erdos_30_R1_H1_R2_H1_R1.H1 := by
  intro n hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  constructor
  · exact Real.rpow_pos_of_pos hn0 _
  · have hlt : (n : ℝ) ^ ((21 : ℝ) / 40) < (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hn1 (by norm_num)
    simpa [Real.rpow_one] using hlt
