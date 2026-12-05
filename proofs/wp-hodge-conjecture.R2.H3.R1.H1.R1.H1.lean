import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H1_R1

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1.H1 := by
  intro k d n hk hkd hkn
  by_cases h2 : k = 2
  · left; exact ⟨h2, by omega, by omega⟩
  · right; exact ⟨by omega, by omega, by omega, hkd, hkn⟩
