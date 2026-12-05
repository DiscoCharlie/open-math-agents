import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R3_H1_R1

/-!
# Proof of `PoincareConjecture.poincare_conjecture.variants.dimension_two.R1.H4.R3.H1.R1.H1`

Derives `SecondCountableTopology`, `LocallyCompactSpace`, `MetrizableSpace`, and `Nonempty`
for compact connected Hausdorff 2-manifolds with `EuclideanHalfSpace 2` charts.
-/

open TopologicalSpace in
open scoped Manifold in
theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R3_H1_R1.H1 := by
  intro M _ _ _ _ _
  have : SecondCountableTopology (EuclideanHalfSpace 2) := by
    unfold EuclideanHalfSpace
    infer_instance
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) M
  have : LocallyCompactSpace M := WeaklyLocallyCompactSpace.locallyCompactSpace
  have : MetrizableSpace M := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  have : Nonempty M := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
