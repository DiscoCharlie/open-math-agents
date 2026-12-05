import OMAReductions.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1_H2_R1

theorem OMA.solution :
    OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1_H2_R1.H1 := by
  intro s
  rcases lt_trichotomy s.im 0 with hlt | heq | hgt
  · exact Or.inr (Or.inr hlt)
  · exact Or.inl heq
  · exact Or.inr (Or.inl hgt)
