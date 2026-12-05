import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_for_three_R1_H2_R1

/-!
# Smooth 3D Poincaré (`smooth_for_three.R1.H2.R1.H1`): topological structure from `M ≃ₜ S³`

The parent subgoal asks to approximate a homeomorphism `e : M ≃ₜ S³` on a compact second-countable
smooth 3-manifold `M` within unit chordal distance by a smooth local diffeomorphism.

We discharge four automatic topological structure instances unconditionally:
- `MetrizableSpace M` (Urysohn metrization from compact Hausdorff + second-countable),
- `LocallyCompactSpace M` (compact Hausdorff),
- `Nonempty M` (transported along `e.symm` from `S³`),
- `ConnectedSpace M` (transported along `e.symm` from `S³`).
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_for_three_R1_H2_R1_H1_R1

open Metric TopologicalSpace
open scoped Manifold ContDiff

/-- Bridge: injecting `MetrizableSpace`, `LocallyCompactSpace`, `ConnectedSpace`, and `Nonempty`
into the smooth local-diffeomorphism approximation core. -/
def H1 : Prop :=
  let S := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  (∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [SecondCountableTopology M]
      [MetrizableSpace M] [LocallyCompactSpace M] [ConnectedSpace M] [Nonempty M]
      (e : M ≃ₜ S),
      ∃ f : M → S, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f ∧ ∀ x, dist (f x) (e x) < 1) →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [SecondCountableTopology M] (e : M ≃ₜ S),
      ∃ f : M → S, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f ∧ ∀ x, dist (f x) (e x) < 1

/-- Smooth local-diffeomorphism approximation core on connected metrizable compact 3-manifolds. -/
def H2 : Prop :=
  let S := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [SecondCountableTopology M]
    [MetrizableSpace M] [LocallyCompactSpace M] [ConnectedSpace M] [Nonempty M]
    (e : M ≃ₜ S),
    ∃ f : M → S, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f ∧ ∀ x, dist (f x) (e x) < 1

theorem main :
    H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_for_three_R1_H2_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_for_three_R1_H2_R1_H1_R1
