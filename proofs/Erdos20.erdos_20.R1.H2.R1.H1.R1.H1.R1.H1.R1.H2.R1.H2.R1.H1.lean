import OMAReductions.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m L cap hL hcap hlt
  have hclog : 1 ≤ Nat.clog 2 L := by
    have h2 : Nat.clog 2 2 = 1 := by decide
    have hmono : Nat.clog 2 2 ≤ Nat.clog 2 L := Nat.clog_mono_right 2 hL
    omega
  refine ⟨hclog, ?_⟩
  have hclog_r : (1 : ℝ) ≤ (Nat.clog 2 L : ℝ) := by exact_mod_cast hclog
  have hm_gt : (1 : ℝ) < (m : ℝ) := by linarith
  have hm1 : 1 < m := by exact_mod_cast hm_gt
  omega
