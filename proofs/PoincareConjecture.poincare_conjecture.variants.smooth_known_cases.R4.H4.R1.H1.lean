import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H4_R1

/-!
# Proof of `PoincareConjecture.poincare_conjecture.variants.smooth_known_cases.R4.H4.R1.H1`

Splits `{6, 12, 56, 61}` into `{6, 12, 56}` and `{61}` and derives `LocallyCompactSpace`,
`ConnectedSpace`, and `Nonempty`.
-/

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H4_R1.H1 := by
  intro n hn
  constructor
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn ⊢
    rcases hn with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr rfl
  · intro M _ _ _ _
    haveI : LocallyCompactSpace M :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
    haveI : ConnectedSpace M := PathConnectedSpace.connectedSpace
    haveI : Nonempty M := inferInstance
    exact ⟨inferInstance, inferInstance, inferInstance⟩
