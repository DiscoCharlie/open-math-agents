import OMAReductions.R_Erdos13_erdos_13_variants_general_R3_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1_H2_R1.H1 := by
  intro hnat r hr
  obtain ⟨C, hC⟩ := hnat r hr
  refine ⟨(C : ℝ) / ((r : ℝ) + 1), fun N A hsub hfree => ?_⟩
  have h1 := hC N A hsub hfree
  have h1R : (((r + 1 : ℕ) : ℝ)) * (A.card : ℝ) ≤ (N : ℝ) + (C : ℝ) := by exact_mod_cast h1
  have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  rw [Nat.cast_add, Nat.cast_one] at h1R
  rw [← add_div, le_div_iff₀ hrpos]
  linarith
