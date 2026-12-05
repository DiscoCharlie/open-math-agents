import OMAReductions.R_RiemannZetaValues_irrational_eleven_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_eleven_R1_H2_R1.H1 := by
  intro P hall
  rw [Filter.frequently_atTop]
  intro N
  rcases hall N with ⟨n, hn, hPn⟩
  exact ⟨n, le_trans (le_max_left N 1) hn, hPn⟩
