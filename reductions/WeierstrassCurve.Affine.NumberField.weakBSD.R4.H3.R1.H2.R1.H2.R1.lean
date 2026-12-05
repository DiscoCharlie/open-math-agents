import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1_H2_R1

open WeierstrassCurve

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : Affine K) [E.IsElliptic],
    E.Δ ≠ 0 ∧ 1 ≤ Module.finrank ℚ K

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ) (d : ℤ),
    E.Δ ≠ 0 → 1 ≤ Module.finrank ℚ K →
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (d : WithTop ℤ) →
    (Module.finrank ℤ E.Point : ℤ) ≤ d

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L d hL hord
  rcases h1 K E with ⟨hΔ, hdeg⟩
  exact h2 K E L d hΔ hdeg hL hord

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1_H2_R1
