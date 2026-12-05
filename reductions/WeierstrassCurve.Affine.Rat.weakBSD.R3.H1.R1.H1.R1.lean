import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≠ 0

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.Δ ≠ 0 →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1.H1 := by
  intro h1 h2 E _
  exact h2 E (h1 E)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1_H1_R1
