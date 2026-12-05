import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2
import Mathlib

/-!
# Automatic Local Compactness, Metrizability, & Compact/Noncompact Split for Uniformization (`PoincareConjecture.dimension_two.R1.H4.R2.H2.R1`)

We deepen `OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2.H2`
(the Uniformization Theorem for simply connected Riemann surfaces) by:

1. **Automatic Local Compactness & Urysohn Metrizability (`H1`)**: every Hausdorff
   second-countable Riemann surface `M` (`[T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]`)
   is automatically locally compact (via `ChartedSpace.locallyCompactSpace ℂ M`) and metrizable
   (via `TopologicalSpace.metrizableSpace_of_t3_secondCountable`).
2. **Elliptic (Compact) vs Parabolic/Hyperbolic (Noncompact) Split (`H2`, `H3`)**: separates
   compact simply connected Riemann surfaces (uniformized by `OnePoint ℂ ≅ S²`) from noncompact
   simply connected Riemann surfaces (uniformized by `ℂ` or `𝔻`), equipping both with
   `[LocallyCompactSpace M]` and `[MetrizableSpace M]`.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H2_R1

open TopologicalSpace
open scoped Manifold ContDiff

/-- Every Hausdorff second-countable Riemann surface is automatically locally compact and metrizable. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M],
    LocallyCompactSpace M ∧ MetrizableSpace M

/-- Elliptic uniformization core: compact simply connected metrizable Riemann surfaces. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M] [SimplyConnectedSpace M]
    [LocallyCompactSpace M] [MetrizableSpace M] [CompactSpace M],
    ∃ f : M → OnePoint ℂ, Topology.IsOpenEmbedding f

/-- Parabolic/hyperbolic uniformization core: noncompact simply connected metrizable Riemann surfaces. -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M] [SimplyConnectedSpace M]
    [LocallyCompactSpace M] [MetrizableSpace M],
    ¬ CompactSpace M →
    ∃ f : M → OnePoint ℂ, Topology.IsOpenEmbedding f

theorem main : H1 → H2 → H3 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2.H2 := by
  intro hloc hcomp hnoncomp M _ _ _ _ _ _
  obtain ⟨hlc, hmet⟩ := hloc M
  by_cases hc : CompactSpace M
  · exact @hcomp M _ _ _ _ _ _ hlc hmet hc
  · exact @hnoncomp M _ _ _ _ _ _ hlc hmet hc

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H2_R1
