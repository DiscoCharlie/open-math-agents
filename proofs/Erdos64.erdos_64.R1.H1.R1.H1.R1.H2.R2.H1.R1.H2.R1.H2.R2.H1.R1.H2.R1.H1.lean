import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro A _ _ a b hgen ha hb hodd hnil
  have hnc : a * b ≠ b * a := by
    intro hcomm_ab
    have hcomm_all : ∀ x y : A, x * y = y * x := by
      have hmem_center : ∀ x ∈ ({a, b} : Set A), x ∈ Subgroup.center A := by
        intro x hx
        rw [Subgroup.mem_center_iff]
        have hcent : Subgroup.closure ({a, b} : Set A) ≤ Subgroup.centralizer ({x} : Set A) := by
          rw [Subgroup.closure_le]
          intro g hg
          rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
          intro y hy
          rw [Set.mem_singleton_iff] at hy; subst hy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hg
          rcases hx with rfl | rfl <;> rcases hg with rfl | rfl
          · rfl
          · exact hcomm_ab
          · exact hcomm_ab.symm
          · rfl
        intro g
        have hg_top : g ∈ Subgroup.closure ({a, b} : Set A) := by rw [hgen]; trivial
        exact (Subgroup.mem_centralizer_iff.mp (hcent hg_top) x rfl).symm
      have htop : Subgroup.center A = ⊤ :=
        eq_top_iff.mpr (hgen ▸ (Subgroup.closure_le _).mpr hmem_center)
      intro x y
      have hx : x ∈ Subgroup.center A := by rw [htop]; trivial
      exact (Subgroup.mem_center_iff.mp hx y).symm
    letI : CommGroup A := { ‹Group A› with mul_comm := hcomm_all }
    exact hnil inferInstance
  have hord : ∀ g : A, g ≠ 1 → Odd (orderOf g) ∧ 3 ≤ orderOf g := by
    intro g hg
    have hdvd : orderOf g ∣ Nat.card A := orderOf_dvd_natCard g
    have hodd_g : Odd (orderOf g) := by
      rcases hdvd with ⟨k, hk⟩
      rw [hk] at hodd
      exact (Nat.odd_mul.mp hodd).1
    have hne1 : orderOf g ≠ 1 := fun h => hg (orderOf_eq_one_iff.mp h)
    have hpos : 0 < orderOf g := orderOf_pos g
    rcases hodd_g with ⟨m, hm⟩
    exact ⟨⟨m, hm⟩, by omega⟩
  rcases hord a ha with ⟨hoa, h3a⟩
  rcases hord b hb with ⟨hob, h3b⟩
  exact ⟨hnc, hoa, h3a, hob, h3b⟩
