import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1

open scoped Manifold ContDiff

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1_H1_R1

def H1 : Prop :=
  (∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [CompactSpace M] [IsEmpty M],
      ∃ atlas : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M, letI := atlas;
        IsManifold (𝓡 2) ∞ M) ∧
  (∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [Nonempty M],
      Infinite M)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [CompactSpace M] [Nonempty M] [Infinite M],
    ∃ atlas : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M, letI := atlas;
      IsManifold (𝓡 2) ∞ M

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1.H1 := by
  intro h1 h2 M _ _ _ _
  rcases h1 with ⟨hempty, hinf⟩
  by_cases hne : Nonempty M
  · haveI : Nonempty M := hne
    haveI : Infinite M := hinf M
    exact h2 M
  · haveI : IsEmpty M := not_nonempty_iff.mp hne
    exact hempty M

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1_H1_R1
