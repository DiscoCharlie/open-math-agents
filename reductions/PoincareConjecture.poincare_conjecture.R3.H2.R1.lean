import OMAReductions.R_PoincareConjecture_poincare_conjecture_R3

/-!
# Topological 3D Poincaré (`R3.H2`): automatic second-countability, metrizability & connectedness

The parent subgoal asks that every compact Hausdorff simply connected topological 3-manifold `M`
is homeomorphic to `S^3`.

Every compact locally Euclidean Hausdorff space automatically carries:
1. `SecondCountableTopology M` (compact implies `SigmaCompactSpace`, hence `ChartedSpace.secondCountable_of_sigmaCompact`),
2. `LocallyCompactSpace M` (from `CompactSpace M` and `T2Space M`),
3. `MetrizableSpace M` (Urysohn metrization: compact Hausdorff implies `RegularSpace`, combined with `SecondCountableTopology`),
4. `ConnectedSpace M` (from `SimplyConnectedSpace M`).

We discharge all four topological structure instances so downstream geometric/Ricci-flow steps
receive a connected compact metrizable second-countable 3-manifold directly.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_R3_H2_R1

open TopologicalSpace

/-- Bridge: feeding automatic `SecondCountableTopology`, `LocallyCompactSpace`, `MetrizableSpace`,
and `ConnectedSpace` into the compact simply connected 3-manifold core. -/
def H1 : Prop :=
  (∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [SecondCountableTopology M] [LocallyCompactSpace M] [MetrizableSpace M] [ConnectedSpace M],
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M],
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- Compact simply connected 3-manifold core with certified second-countability, local compactness,
metrizability, and connectedness. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [SecondCountableTopology M] [LocallyCompactSpace M] [MetrizableSpace M] [ConnectedSpace M],
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_R3.H2 := fun h1 h2 => h1 h2

end OMA.R_PoincareConjecture_poincare_conjecture_R3_H2_R1
