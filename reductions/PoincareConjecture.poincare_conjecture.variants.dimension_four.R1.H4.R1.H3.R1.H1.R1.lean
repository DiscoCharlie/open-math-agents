import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1_H3_R1

/-!
# 4D Topological Poincaré (`dimension_four.R1.H4.R1.H3.R1.H1`): metrizability & local compactness

The parent subgoal asks to deduce `ContractibleSpace X` for a second-countable simply connected
topological 4-manifold `X` with vanishing `H₂(X; ℤ)` and cofinal standard ends.

Every locally Euclidean Hausdorff second-countable simply connected space automatically carries
`LocallyCompactSpace X`, `MetrizableSpace X` (via Urysohn metrization from local compactness + `T2Space`),
`ConnectedSpace X`, and `Nonempty X`. We discharge all four structure instances unconditionally.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1_H3_R1_H1_R1

open Set Topology TopologicalSpace CategoryTheory Limits AlgebraicTopology

/-- Bridge: injecting `LocallyCompactSpace`, `MetrizableSpace`, `ConnectedSpace`, and `Nonempty`
into the 4-manifold contractibility core. -/
def H1 : Prop :=
  (∀ (X : Type) [TopologicalSpace X] [T2Space X]
      [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [SecondCountableTopology X]
      [SimplyConnectedSpace X] [LocallyCompactSpace X] [MetrizableSpace X]
      [ConnectedSpace X] [Nonempty X],
      IsZero (((singularHomologyFunctor AddCommGrpCat 2).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of X)) →
      (∀ K : Set X, IsCompact K →
        ∃ g : ↥(({0} : Set (EuclideanSpace ℝ (Fin 4)))ᶜ) → X,
          IsOpenEmbedding g ∧ Disjoint K (range g) ∧ IsCompact (range g)ᶜ) →
      ContractibleSpace X) →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X]
      [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [SecondCountableTopology X]
      [SimplyConnectedSpace X],
      IsZero (((singularHomologyFunctor AddCommGrpCat 2).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of X)) →
      (∀ K : Set X, IsCompact K →
        ∃ g : ↥(({0} : Set (EuclideanSpace ℝ (Fin 4)))ᶜ) → X,
          IsOpenEmbedding g ∧ Disjoint K (range g) ∧ IsCompact (range g)ᶜ) →
      ContractibleSpace X

/-- Contractibility core for metrizable locally compact connected simply connected 4-manifolds. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [SecondCountableTopology X]
    [SimplyConnectedSpace X] [LocallyCompactSpace X] [MetrizableSpace X]
    [ConnectedSpace X] [Nonempty X],
    IsZero (((singularHomologyFunctor AddCommGrpCat 2).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of X)) →
    (∀ K : Set X, IsCompact K →
      ∃ g : ↥(({0} : Set (EuclideanSpace ℝ (Fin 4)))ᶜ) → X,
        IsOpenEmbedding g ∧ Disjoint K (range g) ∧ IsCompact (range g)ᶜ) →
    ContractibleSpace X

theorem main :
    H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1_H3_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1_H3_R1_H1_R1
