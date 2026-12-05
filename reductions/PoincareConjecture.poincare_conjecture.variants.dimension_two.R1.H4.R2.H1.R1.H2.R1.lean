import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1

open scoped Manifold ContDiff

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [SimplyConnectedSpace M], Nonempty M ∧ PathConnectedSpace M ∧ Infinite M

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    [SimplyConnectedSpace M] [CompactSpace M] [Nonempty M] [PathConnectedSpace M] [Infinite M],
    ∃ atlas : ChartedSpace ℂ M, letI := atlas; IsManifold 𝓘(ℂ) ω M

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1.H2 := by
  intro h1 h2 M _ _ _ _ _ _
  rcases h1 M with ⟨hne, hpc, hinf⟩
  haveI := hne
  haveI := hpc
  haveI := hinf
  exact h2 M

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1_H2_R1
