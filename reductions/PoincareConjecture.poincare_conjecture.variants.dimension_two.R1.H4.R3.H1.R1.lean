import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R3

/-!
# 2D Surface Classification (`dimension_two.R1.H4.R3.H1`): second-countability & Urysohn metrizability

The parent subgoal states the closed polygon classification theorem for compact connected Hausdorff
boundaryless topological 2-manifolds (`ChartedSpace (EuclideanHalfSpace 2) M`).

Every compact Hausdorff locally Euclidean-half-space manifold automatically carries
`SecondCountableTopology M`, `LocallyCompactSpace M`, `MetrizableSpace M` (Urysohn metrization),
and `Nonempty M` (from `ConnectedSpace M`). We discharge all four structure instances unconditionally.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R3_H1_R1

open TopologicalSpace
open scoped Manifold

/-- Automatic `SecondCountableTopology`, `LocallyCompactSpace`, `MetrizableSpace`, and `Nonempty`
for compact connected Hausdorff topological 2-manifolds with half-space charts. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 2) M],
    SecondCountableTopology M ∧ LocallyCompactSpace M ∧ MetrizableSpace M ∧ Nonempty M

/-- Closed 2-manifold polygon classification core with certified second-countability, local
compactness, metrizability, and nonemptiness. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 0 M]
    [BoundarylessManifold (𝓡∂ 2) M]
    [SecondCountableTopology M] [LocallyCompactSpace M] [MetrizableSpace M] [Nonempty M],
    let disc := Metric.closedBall (0 : ℂ) 1
    let b := fun t : ℝ => (⟨t.fourierChar, t.fourierChar.2.le⟩ : disc)
    let r := fun (orient : Bool) (p : ℕ) (a c : disc) =>
      ∃ (i : Fin p) (t : Set.Icc (0:ℝ) 1),
        if orient then
          (a = b ((4*i.val+t.val)/(4*p)) ∧ c = b ((4*i.val+3-t.val)/(4*p))) ∨
          (a = b ((4*i.val+1+t.val)/(4*p)) ∧ c = b ((4*i.val+4-t.val)/(4*p)))
        else a = b ((2*i.val+t.val)/(2*p)) ∧ c = b ((2*i.val+1+t.val)/(2*p))
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
      ∃ (orient : Bool) (p : ℕ), 0 < p ∧ Nonempty (M ≃ₜ Quot (r orient p))

theorem main :
    H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R3.H1 := by
  intro h1 h2 M _ _ _ _ _ _ _
  obtain ⟨hSC, hLC, hMet, hNe⟩ := h1 M
  exact h2 M

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R3_H1_R1
