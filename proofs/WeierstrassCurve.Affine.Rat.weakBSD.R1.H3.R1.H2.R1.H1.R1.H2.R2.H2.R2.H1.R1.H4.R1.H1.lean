import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1_H4_R1

open WeierstrassCurve

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1_H4_R1.H1 := by
  intro t ht
  have ht_props : (t ∈ ({-3375, -32768, -884736, -12288000, -884736000, -147197952000,
      -262537412640768000} : Set ℚ) ∨ t ∈ ({8000, 54000, 287496, 16581375} : Set ℚ)) ∧
      t ≠ 0 ∧ t - 1728 ≠ 0 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by tauto, by norm_num, by norm_num⟩
  rcases ht_props with ⟨hsplit, ht0, ht1728⟩
  refine ⟨hsplit, fun d hd => ?_⟩
  dsimp only
  have hΔ_eq : (WeierstrassCurve.mk (0 : ℚ) 0 0 (-3 * (t / (t - 1728)) * d ^ 2)
      (-2 * (t / (t - 1728)) * d ^ 3)).Δ =
      2985984 * t ^ 2 * d ^ 6 / (t - 1728) ^ 3 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    field_simp [ht1728]
    ring
  have hc4_eq : (WeierstrassCurve.mk (0 : ℚ) 0 0 (-3 * (t / (t - 1728)) * d ^ 2)
      (-2 * (t / (t - 1728)) * d ^ 3)).c₄ =
      144 * (t / (t - 1728)) * d ^ 2 := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  refine ⟨?_, ?_⟩
  · rw [hΔ_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0))
      (pow_ne_zero 6 hd)) (pow_ne_zero 3 ht1728)
  · rw [hc4_eq, hΔ_eq]
    field_simp [ht1728]
    ring
