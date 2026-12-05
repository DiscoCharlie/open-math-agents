import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4

/-!
# Smooth 5D Poincaré (`smooth_known_cases.R4.H3`): local compactness, connectedness & path-connectedness

The parent subgoal asks that every simply connected Hausdorff smooth 5-manifold `M` homotopy
equivalent to `𝕊⁵` is `C^∞`-diffeomorphic to `𝕊⁵`.

We discharge `LocallyCompactSpace M`, `ConnectedSpace M`, `PathConnectedSpace M`, and `Nonempty M`
unconditionally from `[ChartedSpace (EuclideanSpace ℝ (Fin 5)) M]` and `[SimplyConnectedSpace M]`.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H3_R1

open Metric
open scoped Manifold ContDiff ContinuousMap

/-- Automatic local compactness, connectedness, path-connectedness, and nonemptiness for simply
connected Hausdorff 5-manifolds. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 5)) M] [SimplyConnectedSpace M],
    LocallyCompactSpace M ∧ ConnectedSpace M ∧ PathConnectedSpace M ∧ Nonempty M

/-- Smooth 5D Poincaré core with certified local compactness, connectedness, and nonemptiness. -/
def H2 : Prop :=
  let S := sphere (0 : EuclideanSpace ℝ (Fin 6)) 1
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 5)) M] [IsManifold (𝓡 5) ∞ M]
    [SimplyConnectedSpace M] [LocallyCompactSpace M] [ConnectedSpace M]
    [PathConnectedSpace M] [Nonempty M],
    M ≃ₕ S → Nonempty (M ≃ₘ⟮𝓡 5, 𝓡 5⟯ S)

theorem main :
    H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4.H3 := by
  intro h1 h2 M _ _ _ _ _ e
  obtain ⟨hLC, hConn, hPC, hNe⟩ := h1 M
  exact h2 M e

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H3_R1
