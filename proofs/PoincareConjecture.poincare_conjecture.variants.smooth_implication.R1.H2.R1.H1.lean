import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R1_H2_R1

/-!
# Proof of `PoincareConjecture.poincare_conjecture.variants.smooth_implication.R1.H2.R1.H1`

Settles empty 3-manifolds vacuously and supplies `MetrizableSpace` and `LocallyCompactSpace`
via Urysohn metrization for nonempty compact second-countable Hausdorff 3-manifolds.
-/

open TopologicalSpace in
open scoped Manifold ContDiff EuclideanGeometry in
theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R1_H2_R1.H1 := by
  intro hcore M _ _ hchart _ _
  by_cases hne : Nonempty M
  · haveI : Nonempty M := hne
    haveI : MetrizableSpace M := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
    haveI : LocallyCompactSpace M := WeaklyLocallyCompactSpace.locallyCompactSpace
    exact hcore M
  · haveI : IsEmpty M := not_nonempty_iff.mp hne
    refine ⟨hchart, ?_⟩
    haveI : HasGroupoid M (contDiffGroupoid ∞ (𝓡 3)) := by
      refine ⟨fun {e e'} _ _ => ⟨?_, ?_⟩⟩
      · intro x hx
        exact IsEmpty.elim ‹IsEmpty M› (e.symm ((𝓡 3).symm x))
      · intro x hx
        exact IsEmpty.elim ‹IsEmpty M› (e'.symm ((𝓡 3).symm x))
    exact ⟨⟩
