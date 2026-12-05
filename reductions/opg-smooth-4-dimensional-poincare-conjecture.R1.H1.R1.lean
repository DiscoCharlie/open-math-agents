import OMAReductions.R_opg_smooth_4_dimensional_poincare_conjecture_R1

open OMA.S_opg_smooth_4_dimensional_poincare_conjecture
open Metric
open scoped Manifold ContDiff ContinuousMap

namespace OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H1_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [ConnectedSpace M],
    Nonempty M ∧ Infinite M

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [ConnectedSpace M],
    Nonempty M → Infinite M →
    Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    CompactSpace M ∧ Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

theorem main : H1 → H2 → OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1.H1 := by
  intro h1 h2
  intro M _ _ _ _ _ _ heq
  rcases h1 M with ⟨hne, hinf⟩
  exact h2 M hne hinf heq

end OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H1_R1
