import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1

open Filter Real Asymptotics

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1.H1 := by
  intro f D M N₀ hD hM hbound
  rw [Asymptotics.isBigO_iff]
  refine ⟨(M : ℝ), Filter.eventually_atTop.mpr ⟨max N₀ 3, fun N hN => ?_⟩⟩
  have h1 := hbound N (le_trans (le_max_left _ _) hN) (le_trans (le_max_right _ _) hN)
  have hrhs_nn : 0 ≤ (N : ℝ) * exp (-(log (log (N : ℝ)) ^ ((1 : ℝ) / (D : ℝ)))) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  exact h1
