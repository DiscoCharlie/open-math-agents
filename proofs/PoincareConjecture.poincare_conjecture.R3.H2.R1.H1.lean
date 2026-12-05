import OMAReductions.R_PoincareConjecture_poincare_conjecture_R3_H2_R1

/-!
# Proof of `PoincareConjecture.poincare_conjecture.R3.H2.R1.H1`

Derives `SecondCountableTopology`, `LocallyCompactSpace`, `MetrizableSpace`, and `ConnectedSpace`
for every compact Hausdorff simply connected topological 3-manifold.
-/

open TopologicalSpace in
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R3_H2_R1.H1 := by
  intro hcore M _ _ _ _ _
  haveI : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  haveI : LocallyCompactSpace M := WeaklyLocallyCompactSpace.locallyCompactSpace
  haveI : MetrizableSpace M := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  haveI : ConnectedSpace M := PathConnectedSpace.connectedSpace
  exact hcore M
