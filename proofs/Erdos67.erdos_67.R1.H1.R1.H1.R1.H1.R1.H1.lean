import OMAReductions.R_Erdos67_erdos_67_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro N₀ X hN0 hX
  have hexp : Real.exp 1 < X := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h16 : (16 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN0
    linarith
  have hlog : 1 < Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  exact ⟨hlog, Real.sqrt_pos.mpr (by linarith)⟩
