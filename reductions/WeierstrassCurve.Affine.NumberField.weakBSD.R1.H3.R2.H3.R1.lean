import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2

open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2_H3_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.Δ ≠ 0 ∧ 1 ≤ Module.finrank ℚ K

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.Δ ≠ 0 → 1 ≤ Module.finrank ℚ K →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 =
        ((Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) : ℕ) : WithTop ℤ)

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2.H3 := by
  intro h1 h2 K _ _ _ E _
  rcases h1 K E with ⟨hΔ, hdeg⟩
  exact h2 K E hΔ hdeg

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2_H3_R1
