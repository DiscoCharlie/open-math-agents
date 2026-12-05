import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H2_R1

/-!
# Proof of `PoincareConjecture.poincare_conjecture.R1.H3.R2.H1.R1.H1.R1.H2.R1.H1`

Derives `MetrizableSpace`, `LocallyCompactSpace`, and `Nonempty` for every compact connected
second-countable Hausdorff space.
-/

open TopologicalSpace in
theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro M _ _ _ _ _
  have : MetrizableSpace M := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  have : LocallyCompactSpace M := WeaklyLocallyCompactSpace.locallyCompactSpace
  have : Nonempty M := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance⟩
