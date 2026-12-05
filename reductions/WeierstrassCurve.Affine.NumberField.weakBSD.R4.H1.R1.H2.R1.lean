import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    E.Δ ≠ 0 ∧ 2 ≤ Module.finrank ℚ K

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.Δ ≠ 0 → 2 ≤ Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1.H2 := by
  intro h1 h2 K _ _ _ E _ hdeg
  rcases h1 K E hdeg with ⟨hΔ, hge2⟩
  exact h2 K E hΔ hge2

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R1
