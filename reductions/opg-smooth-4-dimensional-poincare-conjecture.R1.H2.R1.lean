import OMAReductions.R_opg_smooth_4_dimensional_poincare_conjecture_R1

open OMA.S_opg_smooth_4_dimensional_poincare_conjecture
open Metric
open scoped Manifold ContDiff ContinuousMap

namespace OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H2_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M],
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    Nonempty M ∧ Infinite M ∧ Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [ConnectedSpace M]
    [CompactSpace M],
    Nonempty M → Infinite M →
    Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    Nonempty (Diffeomorph (𝓡 4) (𝓡 4) M (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ∞)

theorem main : H1 → H2 → OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1.H2 := by
  intro h1 h2
  intro M _ _ _ _ _ _ _ hhomeo
  rcases h1 M hhomeo with ⟨hne, hinf, hhom⟩
  exact h2 M hne hinf hhom hhomeo

end OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H2_R1
