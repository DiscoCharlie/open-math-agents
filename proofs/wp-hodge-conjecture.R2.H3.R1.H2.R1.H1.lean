import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R1

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R1.H1 := by
  intro k j d n hk hkj hjd hj2k hjn
  by_cases h : j = k + 2
  · left; exact ⟨h, by omega, by omega⟩
  · right; exact ⟨by omega, by omega, by omega, by omega, by omega, hjd, hj2k, hjn⟩
