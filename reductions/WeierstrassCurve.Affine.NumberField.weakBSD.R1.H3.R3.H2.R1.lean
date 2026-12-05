import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
  IsDedekindDomain TopRep ContRepresentation
open scoped Classical

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3_H2_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.Δ ≠ 0 ∧ 1 ≤ Module.finrank ℚ K

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    E.Δ ≠ 0 → 1 ≤ Module.finrank ℚ K →
    HasseWeil.HasMeromorphicContinuation E L →
    let c := fun (z : cocycles E.galoisRepresentation 1) (σ : Field.absoluteGaloisGroup K) ↦
      ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ
    let Sel := fun (n : ℕ) (z : cocycles E.galoisRepresentation 1) ↦
      (∀ σ, 2 ^ n • c z σ = 0) ∧ π E.galoisRepresentation 1 z ∈ E.tateShafarevich
    let R := fun (n : ℕ) (z w : cocycles E.galoisRepresentation 1) ↦
      ∃ T : E.galoisRepresentation, 2 ^ n • T = 0 ∧
        ∀ σ, c z σ - c w σ = E.galoisRepresentation.ρ σ T - T
    let Reps := fun (n : ℕ) (F : Finset (cocycles E.galoisRepresentation 1)) ↦
      (∀ z ∈ F, Sel n z) ∧ (∀ z, Sel n z → ∃ w ∈ F, R n z w) ∧
        ∀ z ∈ F, ∀ w ∈ F, R n z w → z = w
    ∃ a : ℕ, meromorphicOrderAt L 1 = a ∧
      ∃ N, ∀ n, N ≤ n → ∃ F G, Reps n F ∧ Reps (n + 1) G ∧ G.card ≤ 2 ^ a * F.card

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3.H2 := by
  intro h1 h2 K _ _ _ E _ L hmero
  rcases h1 K E with ⟨hΔ, hdeg⟩
  exact h2 K E L hΔ hdeg hmero

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3_H2_R1
