import OMAReductions.R_Erdos604_erdos_604_variants_average_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_average_R1_H2_R1_H2_R1.H1 := by
  intro n M hn hlt hlog
  have hexp : Real.exp 1 < (n : ℝ) := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog1 : 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  have hM2 : 2 ≤ M := by nlinarith
  have hMn : M < n := by
    have hMsq : ((M : ℝ) ^ 2) < (n : ℝ) ^ 2 := by
      have hMpos : (0 : ℝ) < (M : ℝ) ^ 2 := by
        have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        positivity
      nlinarith
    have hMsqN : M ^ 2 < n ^ 2 := by exact_mod_cast hMsq
    nlinarith
  exact ⟨hlog1, hM2, hMn⟩
