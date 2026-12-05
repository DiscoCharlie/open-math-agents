import OMAReductions.R_Erdos13_erdos_13_variants_general_R3_H2_R1_H1_R1

theorem OMA.solution :
    OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1_H1_R1.H1 := by
  intro C N a h
  have hR : (3 : ℝ) * (a : ℝ) ≤ (N : ℝ) + 3 * (C : ℝ) := by exact_mod_cast h
  linarith
