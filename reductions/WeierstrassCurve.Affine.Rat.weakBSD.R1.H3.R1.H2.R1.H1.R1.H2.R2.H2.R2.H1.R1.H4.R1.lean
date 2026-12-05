import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1

open WeierstrassCurve ModularForm Matrix MatrixGroups

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1_H4_R1

def H1 : Prop :=
  ∀ t : ℚ, t ∈ ({-3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ) →
    (t ∈ ({-3375, -32768, -884736, -12288000, -884736000, -147197952000,
        -262537412640768000} : Set ℚ) ∨
      t ∈ ({8000, 54000, 287496, 16581375} : Set ℚ)) ∧
    ∀ d : ℚ, d ≠ 0 →
      let W : WeierstrassCurve ℚ :=
        ⟨0, 0, 0, -3 * (t / (t - 1728)) * d ^ 2, -2 * (t / (t - 1728)) * d ^ 3⟩
      W.Δ ≠ 0 ∧ W.c₄ ^ 3 = t * W.Δ

def H2 : Prop :=
  ∀ t : ℚ, t ∈ ({-3375, -32768, -884736, -12288000, -884736000, -147197952000,
      -262537412640768000} : Set ℚ) →
    ∀ d : ℚ, d ≠ 0 →
      let W : WeierstrassCurve ℚ :=
        ⟨0, 0, 0, -3 * (t / (t - 1728)) * d ^ 2, -2 * (t / (t - 1728)) * d ^ 3⟩
      W.Δ ≠ 0 → W.c₄ ^ 3 = t * W.Δ →
      ∃ N : ℕ, 0 < N ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
          ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

def H3 : Prop :=
  ∀ t : ℚ, t ∈ ({8000, 54000, 287496, 16581375} : Set ℚ) →
    ∀ d : ℚ, d ≠ 0 →
      let W : WeierstrassCurve ℚ :=
        ⟨0, 0, 0, -3 * (t / (t - 1728)) * d ^ 2, -2 * (t / (t - 1728)) * d ^ 3⟩
      W.Δ ≠ 0 → W.c₄ ^ 3 = t * W.Δ →
      ∃ N : ℕ, 0 < N ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
          ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1.H4 := by
  intro h1 h2 h3
  intro t ht d hd
  rcases h1 t ht with ⟨hsplit, hcurve⟩
  rcases hcurve d hd with ⟨hΔ, hj⟩
  rcases hsplit with hneg | hpos
  · exact h2 t hneg d hd hΔ hj
  · exact h3 t hpos d hd hΔ hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1_H4_R1
