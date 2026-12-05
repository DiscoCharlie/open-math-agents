import OMAReductions.R_Erdos92_erdos_92_variants_weak_R2_H2_R1

open NumberField

theorem OMA.solution :
    OMA.R_Erdos92_erdos_92_variants_weak_R2_H2_R1.H1 := by
  intro K _ _ _
  dsimp only
  have hd : 1 ≤ Module.finrank ℚ (maximalRealSubfield K) := Module.finrank_pos
  refine ⟨hd, ?_⟩
  have hdR : (0 : ℝ) < (Module.finrank ℚ (maximalRealSubfield K) : ℝ) := by exact_mod_cast hd
  linarith
