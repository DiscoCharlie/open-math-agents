import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1_H2_R1

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≠ 0

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    E.Δ ≠ 0 →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    1 ≤ Module.finrank ℤ E.Point

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 E _ L hL hord
  exact h2 E L (h1 E) hL hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1_H2_R1_H2_R1
