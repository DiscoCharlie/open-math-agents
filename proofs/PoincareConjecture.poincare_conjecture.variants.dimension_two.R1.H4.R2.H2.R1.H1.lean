import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H2_R1

/-!
Proof of `PoincareConjecture.poincare_conjecture.variants.dimension_two.R1.H4.R2.H2.R1.H1`.

Because `ℂ` is locally compact, `ChartedSpace.locallyCompactSpace ℂ M` yields
`LocallyCompactSpace M`. Every locally compact Hausdorff (`T2Space`) space is regular (`T3Space`),
so `TopologicalSpace.metrizableSpace_of_t3_secondCountable M` establishes `MetrizableSpace M`.
-/

namespace OMA.P_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H2_R1_H1

open TopologicalSpace

end OMA.P_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H2_R1_H1

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H2_R1.H1 := by
  intro M _ _ _ _
  have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  exact ⟨hlc, TopologicalSpace.metrizableSpace_of_t3_secondCountable M⟩
