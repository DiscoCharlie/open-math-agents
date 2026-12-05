import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R2_H1_R1

/-!
# Proof of `PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R1.H4.R2.H1.R1.H1`

Discharges automatic second-countability, local compactness, Urysohn metrizability, connectedness,
nonemptiness, and degenerate two-cell redundancy cases.
-/

open Set Metric Topology TopologicalSpace in
theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R2_H1_R1.H1 := by
  intro hcore n hn M _ _ _ _ _ e A B C u v w hA hB hC hu hv hw hAu hBv hCw
  by_cases hredA : A ⊆ range v ∪ range w
  · refine ⟨v, w, hv, hw, ?_⟩
    intro x hx
    rcases hx with (hxA | hxB) | hxC
    · exact hredA hxA
    · exact Or.inl (hBv hxB)
    · exact Or.inr (hCw hxC)
  by_cases hredB : B ⊆ range u ∪ range w
  · refine ⟨u, w, hu, hw, ?_⟩
    intro x hx
    rcases hx with (hxA | hxB) | hxC
    · exact Or.inl (hAu hxA)
    · exact hredB hxB
    · exact Or.inr (hCw hxC)
  by_cases hredC : C ⊆ range u ∪ range v
  · refine ⟨u, v, hu, hv, ?_⟩
    intro x hx
    rcases hx with (hxA | hxB) | hxC
    · exact Or.inl (hAu hxA)
    · exact Or.inr (hBv hxB)
    · exact hredC hxC
  haveI : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  haveI : LocallyCompactSpace M := WeaklyLocallyCompactSpace.locallyCompactSpace
  haveI : MetrizableSpace M := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  haveI : ConnectedSpace M := PathConnectedSpace.connectedSpace
  haveI : Nonempty M := inferInstance
  exact hcore n hn M e A B C u v w hA hB hC hu hv hw hAu hBv hCw hredA hredB hredC
