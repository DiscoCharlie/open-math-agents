import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1_H3_R1_H1_R1

/-!
# Proof of `PoincareConjecture.poincare_conjecture.variants.dimension_four.R1.H4.R1.H3.R1.H1.R1.H1`

Derives `LocallyCompactSpace`, `MetrizableSpace`, `ConnectedSpace`, and `Nonempty` for every
second-countable simply connected Hausdorff topological 4-manifold.
-/

open TopologicalSpace in
theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro hcore X _ _ _ _ _ hhom hends
  haveI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) X
  haveI : MetrizableSpace X := TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  haveI : ConnectedSpace X := PathConnectedSpace.connectedSpace
  haveI : Nonempty X := inferInstance
  exact hcore X hhom hends
