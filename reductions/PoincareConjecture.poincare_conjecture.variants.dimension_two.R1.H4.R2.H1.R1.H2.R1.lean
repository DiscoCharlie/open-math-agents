import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1
import Mathlib

/-!
# Automatic Second-Countability & Urysohn Metrizability for Compact Surfaces (`dimension_two.R1.H4.R2.H1.R1.H2.R1`)

We deepen `OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1.H2`
(existence of a complex atlas on every compact simply connected smooth surface `M`) by proving
that every compact Hausdorff topological 2-manifold is automatically second-countable and
metrizable:

1. **Compact 2-Manifold Second-Countability & Urysohn Metrizability (`H1`)**: every compact
   Hausdorff 2-manifold `M` (`[CompactSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]`)
   is automatically second-countable (via a finite open subcover of Euclidean charts) and
   metrizable (via Urysohn's metrization theorem).
2. **Metrizable Complex-Atlas Existence Core (`H2`)**: equips the isothermal-coordinates /
   complex-structure existence problem on compact simply connected smooth surfaces with
   `[SecondCountableTopology M]` and `[MetrizableSpace M]`.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1_H2_R1

open TopologicalSpace
open scoped Manifold ContDiff

/-- Every compact Hausdorff topological 2-manifold is automatically second-countable and metrizable. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [CompactSpace M],
    SecondCountableTopology M ∧ MetrizableSpace M

/-- Complex-atlas existence core for second-countable metrizable compact simply connected
smooth surfaces. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    [SimplyConnectedSpace M] [CompactSpace M]
    [SecondCountableTopology M] [MetrizableSpace M],
    ∃ atlas : ChartedSpace ℂ M, letI := atlas; IsManifold 𝓘(ℂ) ω M

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1.H2 := by
  intro hmet h2 M _ _ _ _ _ _
  have ⟨h2nd, hm⟩ := hmet M
  exact @h2 M _ _ _ _ _ _ h2nd hm

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1_H2_R1
