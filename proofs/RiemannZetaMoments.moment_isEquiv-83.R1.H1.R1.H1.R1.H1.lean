import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_83_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1_H1_R1_H1_R1.H1 := by
  intro C x y t _ h
  calc x ≤ (C : ℝ) * (|y| / Real.sqrt t + 1) := h
    _ = (C : ℝ) * |y| / Real.sqrt t + (C : ℝ) := by ring
