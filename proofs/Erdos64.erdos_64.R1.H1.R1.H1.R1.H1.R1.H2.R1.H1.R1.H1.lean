import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro A _ _ hcomm
  have hnc : ∃ x y : A, x * y ≠ y * x := by
    by_contra h
    push_neg at h
    have hbot : _root_.commutator A = ⊥ := by
      rw [eq_bot_iff]
      apply Subgroup.commutator_le.mpr
      intro x _ y _
      rw [Subgroup.mem_bot, commutatorElement_def, h x y]
      group
    apply hcomm
    rw [hbot]
    intro g
    refine ⟨0, ?_⟩
    simpa using Subtype.ext (Subgroup.mem_bot.mp g.2)
  have hntop : ¬ IsPGroup 2 (⊤ : Subgroup A) := by
    intro htop
    apply hcomm
    intro g
    obtain ⟨k, hk⟩ := htop ⟨g.1, Subgroup.mem_top g.1⟩
    refine ⟨k, Subtype.ext ?_⟩
    simpa using congr_arg Subtype.val hk
  have h3 : 3 ≤ Fintype.card A := by
    by_contra hlt
    rcases hnc with ⟨x, y, hxy⟩
    have hpos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨1⟩
    have hcases : Fintype.card A = 1 ∨ Fintype.card A = 2 := by omega
    rcases hcases with h1 | h2
    · haveI : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact hxy (Subsingleton.elim _ _)
    · have hmem : ∀ z : A, z = 1 ∨ z = x := by
        intro z
        by_contra hne
        push_neg at hne
        have hx1 : x ≠ 1 := by
          intro hx1; subst hx1; exact hxy (by simp)
        have h3le : 3 ≤ Fintype.card A := by
          classical
          have hcard : ({1, x, z} : Finset A).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hne.2)]
            simp [hx1.symm, hne.1.symm]
          exact hcard ▸ Finset.card_le_univ _
        omega
      rcases hmem y with rfl | rfl
      · exact hxy (by simp)
      · exact hxy rfl
  exact ⟨hnc, hntop, h3⟩
