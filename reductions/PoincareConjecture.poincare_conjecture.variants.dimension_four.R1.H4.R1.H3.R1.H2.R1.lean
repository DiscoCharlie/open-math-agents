import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1_H3_R1

/-!
# 4D Topological Poincaré (`dimension_four.R1.H4.R1.H3.R1.H2`): empty-set settlement & metrizability

The parent subgoal asks for compact engulfing in a contractible second-countable Hausdorff
4-manifold `X` with cofinal standard ends: every compact `K ⊆ X` lies in the range of an open
embedding `f : ℝ⁴ → X`.

We discharge two unconditional reductions:
1. **Automatic topological structure**: `LocallyCompactSpace X`, `MetrizableSpace X` (Urysohn
   metrization), `ConnectedSpace X`, and `Nonempty X`.
2. **Empty-set settlement (`K = ∅`)**: every nonempty topological 4-manifold admits an explicit
   open Euclidean cell `f : ℝ⁴ → X` (by composing a radial homeomorphism `ℝ⁴ ≃ₜ ball 0 r` with
   the inverse of a local chart), restricting the engulfing core to nonempty compact `K`.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1_H3_R1_H2_R1

open Set Topology TopologicalSpace

/-- Existence of an open Euclidean cell in any nonempty topological 4-manifold, together with
automatic local compactness, metrizability, connectedness, and nonemptiness. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [SecondCountableTopology X] [ContractibleSpace X],
    LocallyCompactSpace X ∧ MetrizableSpace X ∧ ConnectedSpace X ∧ Nonempty X ∧
      ∃ f : EuclideanSpace ℝ (Fin 4) → X, IsOpenEmbedding f

/-- Compact engulfing core restricted to nonempty compact subsets `K` of a metrizable locally
compact connected contractible 4-manifold with standard end. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [SecondCountableTopology X]
    [ContractibleSpace X] [LocallyCompactSpace X] [MetrizableSpace X]
    [ConnectedSpace X] [Nonempty X],
    (∀ K : Set X, IsCompact K →
      ∃ g : ↥(({0} : Set (EuclideanSpace ℝ (Fin 4)))ᶜ) → X,
        IsOpenEmbedding g ∧ Disjoint K (range g) ∧ IsCompact (range g)ᶜ) →
    ∀ K : Set X, IsCompact K → K.Nonempty →
      ∃ f : EuclideanSpace ℝ (Fin 4) → X, IsOpenEmbedding f ∧ K ⊆ range f

theorem main :
    H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 X _ _ _ _ _ hends K hK
  obtain ⟨hLC, hMet, hConn, hNe, f₀, hf₀⟩ := h1 X
  by_cases hKne : K.Nonempty
  · exact h2 X hends K hK hKne
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨f₀, hf₀, by simp [hKne]⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1_H3_R1_H2_R1
