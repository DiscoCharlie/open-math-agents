import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H1_R1_H1_R1.H1 := by
  intro k d hk hkd
  by_cases h1 : k = 1
  · left; exact ⟨h1, by omega⟩
  · right; exact ⟨by omega, by omega, hkd⟩
