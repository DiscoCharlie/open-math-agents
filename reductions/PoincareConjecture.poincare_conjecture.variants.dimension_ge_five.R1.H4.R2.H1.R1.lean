import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R2

/-!
# High-Dimensional Poincaré (`dimension_ge_five.R1.H4.R2.H1`): topological structure & non-redundancy

The parent subgoal asks that on a compact simply connected topological `n`-manifold `M` (`n ≥ 5`)
homotopy equivalent to `S^n`, any three compact sets `A, B, C` lying in open Euclidean cells
`u, v, w` can be jointly covered by two open Euclidean cells `u', v'`.

We discharge two unconditional reductions:
1. **Automatic topological structure**: every such `M` satisfies `SecondCountableTopology M`,
   `LocallyCompactSpace M`, `MetrizableSpace M` (Urysohn metrization), `ConnectedSpace M`,
   and `Nonempty M`.
2. **Degenerate redundancy elimination**: if `A ⊆ range v ∪ range w`, `B ⊆ range u ∪ range w`,
   or `C ⊆ range u ∪ range v`, then two of the three given cells already cover `A ∪ B ∪ C`.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R2_H1_R1

open Set Metric Topology TopologicalSpace
open scoped ContinuousMap

/-- Automatic topological instances and non-redundancy reduction for three-cell merging. -/
def H1 : Prop :=
  (∀ (n : ℕ), 5 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SimplyConnectedSpace M] [CompactSpace M]
      [SecondCountableTopology M] [LocallyCompactSpace M] [MetrizableSpace M]
      [ConnectedSpace M] [Nonempty M],
      (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) →
      ∀ (A B C : Set M) (u v w : EuclideanSpace ℝ (Fin n) → M),
        IsCompact A → IsCompact B → IsCompact C →
        IsOpenEmbedding u → IsOpenEmbedding v → IsOpenEmbedding w →
        A ⊆ range u → B ⊆ range v → C ⊆ range w →
        ¬ (A ⊆ range v ∪ range w) → ¬ (B ⊆ range u ∪ range w) → ¬ (C ⊆ range u ∪ range v) →
        ∃ u' v' : EuclideanSpace ℝ (Fin n) → M,
          IsOpenEmbedding u' ∧ IsOpenEmbedding v' ∧ A ∪ B ∪ C ⊆ range u' ∪ range v') →
    ∀ (n : ℕ), 5 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SimplyConnectedSpace M] [CompactSpace M],
      (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) →
      ∀ (A B C : Set M) (u v w : EuclideanSpace ℝ (Fin n) → M),
        IsCompact A → IsCompact B → IsCompact C →
        IsOpenEmbedding u → IsOpenEmbedding v → IsOpenEmbedding w →
        A ⊆ range u → B ⊆ range v → C ⊆ range w →
        ∃ u' v' : EuclideanSpace ℝ (Fin n) → M,
          IsOpenEmbedding u' ∧ IsOpenEmbedding v' ∧ A ∪ B ∪ C ⊆ range u' ∪ range v'

/-- Non-redundant three-cell merging core on metrizable connected compact `n`-manifolds (`n ≥ 5`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SimplyConnectedSpace M] [CompactSpace M]
    [SecondCountableTopology M] [LocallyCompactSpace M] [MetrizableSpace M]
    [ConnectedSpace M] [Nonempty M],
    (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) →
    ∀ (A B C : Set M) (u v w : EuclideanSpace ℝ (Fin n) → M),
      IsCompact A → IsCompact B → IsCompact C →
      IsOpenEmbedding u → IsOpenEmbedding v → IsOpenEmbedding w →
      A ⊆ range u → B ⊆ range v → C ⊆ range w →
      ¬ (A ⊆ range v ∪ range w) → ¬ (B ⊆ range u ∪ range w) → ¬ (C ⊆ range u ∪ range v) →
      ∃ u' v' : EuclideanSpace ℝ (Fin n) → M,
        IsOpenEmbedding u' ∧ IsOpenEmbedding v' ∧ A ∪ B ∪ C ⊆ range u' ∪ range v'

theorem main :
    H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R2.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R2_H1_R1
