import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1_H2_R1

/-!
Proof of `PoincareConjecture.poincare_conjecture.variants.dimension_two.R1.H4.R2.H1.R1.H2.R1.H1`.

1. **Second-countability**: cover the compact 2-manifold `M` by finitely many open coordinate
   chart domains `U_x = (chartAt (EuclideanSpace ℝ (Fin 2)) x).source`, each homeomorphic to an
   open subset of `ℝ²` and hence second-countable. Pushing forward a countable basis of each `U_x`
   along the open inclusion `U_x → M` and taking the finite union yields a countable topological
   basis of `M`.
2. **Urysohn metrizability**: compact Hausdorff spaces are `T3Space`, so
   `TopologicalSpace.metrizableSpace_of_t3_secondCountable` yields `MetrizableSpace M`.
-/

namespace OMA.P_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1_H2_R1_H1

open TopologicalSpace Set

private lemma secondCountable_of_compact_surface (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [CompactSpace M] :
    SecondCountableTopology M := by
  classical
  have hcover : (Set.univ : Set M) ⊆
      ⋃ x : M, (chartAt (EuclideanSpace ℝ (Fin 2)) x).source := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y, mem_chart_source _ y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt (EuclideanSpace ℝ (Fin 2)) x).source)
    (fun x => (chartAt (EuclideanSpace ℝ (Fin 2)) x).open_source)
    hcover
  have hsec : ∀ x : M, SecondCountableTopology ((chartAt (EuclideanSpace ℝ (Fin 2)) x).source) := by
    intro x
    let e := chartAt (EuclideanSpace ℝ (Fin 2)) x
    exact e.toHomeomorphSourceTarget.isInducing.secondCountableTopology
  let baseOf : (x : M) → Set (Set M) := fun x =>
    letI := hsec x
    let B := (TopologicalSpace.exists_countable_basis
      ((chartAt (EuclideanSpace ℝ (Fin 2)) x).source)).choose
    (fun s : Set ((chartAt (EuclideanSpace ℝ (Fin 2)) x).source) => ((↑) '' s : Set M)) '' B
  let B_all : Set (Set M) := ⋃ x ∈ (t : Set M), baseOf x
  have hB_count : B_all.Countable := by
    refine (t.finite_toSet.countable).biUnion fun x _ => ?_
    letI := hsec x
    exact (TopologicalSpace.exists_countable_basis
      ((chartAt (EuclideanSpace ℝ (Fin 2)) x).source)).choose_spec.1.image _
  have hB_open : ∀ u ∈ B_all, IsOpen u := by
    intro u hu
    simp only [B_all, Set.mem_iUnion] at hu
    obtain ⟨x, _, s, hs, rfl⟩ := hu
    letI := hsec x
    have hbasis := (TopologicalSpace.exists_countable_basis
      ((chartAt (EuclideanSpace ℝ (Fin 2)) x).source)).choose_spec.2.2
    have hs_open : IsOpen s := hbasis.isOpen hs
    exact (chartAt (EuclideanSpace ℝ (Fin 2)) x).open_source.isOpenMap_subtype_val s hs_open
  have hB_basis : IsTopologicalBasis B_all := by
    refine isTopologicalBasis_of_isOpen_of_nhds hB_open ?_
    intro p V hp hV
    have hp_cov := ht (Set.mem_univ p)
    simp only [Set.mem_iUnion] at hp_cov
    obtain ⟨x, hxt, hpx⟩ := hp_cov
    letI := hsec x
    have hbasis := (TopologicalSpace.exists_countable_basis
      ((chartAt (EuclideanSpace ℝ (Fin 2)) x).source)).choose_spec.2.2
    have hpre_open : IsOpen (((↑) : (chartAt (EuclideanSpace ℝ (Fin 2)) x).source → M) ⁻¹' V) :=
      hV.preimage continuous_subtype_val
    obtain ⟨s, hsB, hps, hsV⟩ := hbasis.isOpen_iff.mp hpre_open ⟨p, hpx⟩ hp
    refine ⟨((↑) : (chartAt (EuclideanSpace ℝ (Fin 2)) x).source → M) '' s, ?_,
      ⟨⟨p, hpx⟩, hps, rfl⟩, ?_⟩
    · exact Set.mem_biUnion hxt ⟨s, hsB, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hsV hq
  exact ⟨⟨B_all, hB_count, hB_basis.eq_generateFrom⟩⟩

end OMA.P_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1_H2_R1.H1 := by
  intro M _ _ _ _
  have h2nd : SecondCountableTopology M :=
    OMA.P_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1_H2_R1_H1.secondCountable_of_compact_surface M
  exact ⟨h2nd, TopologicalSpace.metrizableSpace_of_t3_secondCountable M⟩
