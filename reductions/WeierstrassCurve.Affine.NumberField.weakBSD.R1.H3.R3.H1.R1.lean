import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
open scoped Classical

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3_H1_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.Δ ≠ 0 ∧ 1 ≤ Module.finrank ℚ K

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.Δ ≠ 0 → 1 ≤ Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3.H1 := by
  intro h1 h2 K _ _ _ E _
  rcases h1 K E with ⟨hΔ, hdeg⟩
  exact h2 K E hΔ hdeg

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3_H1_R1
