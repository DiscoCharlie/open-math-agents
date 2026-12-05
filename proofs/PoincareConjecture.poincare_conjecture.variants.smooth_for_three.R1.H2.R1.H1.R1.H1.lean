import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_for_three_R1_H2_R1_H1_R1

/-!
# Proof of `PoincareConjecture.poincare_conjecture.variants.smooth_for_three.R1.H2.R1.H1.R1.H1`

Transports nonemptiness and connectedness from `S³` along `e : M ≃ₜ S³` and derives
Urysohn metrizability and local compactness for `M`.
-/

open Metric TopologicalSpace in
theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_for_three_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_for_three_R1_H2_R1_H1_R1.H1]
  intro hcore M _ _ _ _ _ _ e
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  haveI : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 4)) (by norm_num : (0 : ℝ) ≤ 1))
  haveI : ConnectedSpace M := e.symm.surjective.connectedSpace e.symm.continuous
  haveI : Nonempty M := inferInstance
  haveI : MetrizableSpace M := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  haveI : LocallyCompactSpace M := WeaklyLocallyCompactSpace.locallyCompactSpace
  exact hcore M e
