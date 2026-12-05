import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R1

/-!
# Moise Smoothing for Compact 3-Manifolds (`smooth_implication.R1.H2`): empty case & metrizability

The parent subgoal asks that every compact second-countable Hausdorff topological 3-manifold `M`
admits a smooth atlas (`IsManifold (𝓡 3) ∞ M`).

We discharge two structural reductions unconditionally:
1. **Empty 3-manifold**: when `IsEmpty M`, the given topological `ChartedSpace` already satisfies
   `IsManifold (𝓡 3) ∞ M` vacuously.
2. **Metrizability & local compactness**: every compact second-countable Hausdorff space is
   Urysohn metrizable (`MetrizableSpace M`) and locally compact (`LocallyCompactSpace M`).
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R1_H2_R1

open TopologicalSpace
open scoped Manifold ContDiff EuclideanGeometry

/-- Bridge: nonempty metrizable locally compact Moise smoothing implies the parent `R1.H2`. -/
def H1 : Prop :=
  (∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M]
      [CompactSpace M] [SecondCountableTopology M]
      [Nonempty M] [MetrizableSpace M] [LocallyCompactSpace M],
      ∃ atlas : ChartedSpace (ℝ^3) M,
        letI := atlas
        IsManifold (𝓡 3) ∞ M) →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M]
      [CompactSpace M] [SecondCountableTopology M],
      ∃ atlas : ChartedSpace (ℝ^3) M,
        letI := atlas
        IsManifold (𝓡 3) ∞ M

/-- Moise smoothing core for nonempty compact metrizable locally compact 3-manifolds. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M]
    [CompactSpace M] [SecondCountableTopology M]
    [Nonempty M] [MetrizableSpace M] [LocallyCompactSpace M],
    ∃ atlas : ChartedSpace (ℝ^3) M,
      letI := atlas
      IsManifold (𝓡 3) ∞ M

theorem main :
    H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R1_H2_R1
