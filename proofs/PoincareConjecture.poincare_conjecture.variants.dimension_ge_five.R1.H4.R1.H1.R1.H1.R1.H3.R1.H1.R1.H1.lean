import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1

open Set Topology Metric

private def discreteCWComplex (N : Type) [TopologicalSpace N] [DiscreteTopology N] :
    Topology.CWComplex (Set.univ : Set N) where
  cell n := match n with
    | 0 => N
    | _ + 1 => PEmpty
  map n := match n with
    | 0 => fun x =>
      { toFun := fun _ => x
        invFun := fun _ => 0
        source := ball (0 : Fin 0 → ℝ) 1
        target := {x}
        map_source' := fun _ _ => Set.mem_singleton x
        map_target' := fun _ _ => by simp
        left_inv' := fun f _ => Subsingleton.elim _ _
        right_inv' := fun y hy => (Set.mem_singleton_iff.mp hy).symm }
    | _ + 1 => fun e => PEmpty.elim e
  source_eq n := match n with
    | 0 => fun _ => rfl
    | _ + 1 => fun e => PEmpty.elim e
  continuousOn n := match n with
    | 0 => fun _ => continuousOn_const
    | _ + 1 => fun e => PEmpty.elim e
  continuousOn_symm n := match n with
    | 0 => fun _ => continuousOn_const
    | _ + 1 => fun e => PEmpty.elim e
  pairwiseDisjoint' := by
    rintro ⟨n₁, i₁⟩ _ ⟨n₂, i₂⟩ _ hne
    cases n₁ with
    | zero =>
      cases n₂ with
      | zero =>
        have hi : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        rintro x ⟨_, _, rfl⟩ ⟨_, _, h2⟩
        exact hi h2.symm
      | succ k => exact PEmpty.elim i₂
    | succ k => exact PEmpty.elim i₁
  mapsTo' n := match n with
    | 0 => fun _ => ⟨fun _ => ∅, fun f hf => by
        have h0 : f = 0 := Subsingleton.elim f 0
        rw [h0, Metric.mem_sphere, dist_self] at hf
        norm_num at hf⟩
    | _ + 1 => fun e => PEmpty.elim e
  closed' A _ _ := isClosed_discrete A
  union' := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    refine ⟨0, x, 0, by simp, rfl⟩

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro n N _ _ _ _ hcase
  haveI hdisc : DiscreteTopology N := by
    rcases hcase with rfl | hemp
    · rw [discreteTopology_iff_isOpen_singleton]
      intro x
      let e := chartAt (EuclideanSpace ℝ (Fin 0)) x
      have hsub : e.source = {x} := by
        ext y
        constructor
        · intro hy
          have h1 : e y = e x := Subsingleton.elim _ _
          have h2 := congrArg e.symm h1
          rwa [e.left_inv hy, e.left_inv (mem_chart_source _ x)] at h2
        · intro hy
          rw [Set.mem_singleton_iff.mp hy]
          exact mem_chart_source _ x
      rw [← hsub]
      exact e.open_source
    · infer_instance
  letI : Topology.CWComplex (Set.univ : Set N) := discreteCWComplex N
  refine ⟨N, inferInstance, inferInstance, Set.univ, inferInstance, ?_⟩
  exact ⟨(Homeomorph.Set.univ N).symm.toHomotopyEquiv⟩
