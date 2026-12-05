import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H2_R1

theorem OMA.solution : OMA.R_wp_grand_riemann_hypothesis_R1_H2_R1.H1 := by
  intro s hs
  rcases le_or_gt s.re 1 with hle | hgt
  · exact Or.inl ⟨hs, hle⟩
  · exact Or.inr hgt
