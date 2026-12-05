import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H3_R1

private lemma perm_fin2_comm : ∀ a b : Equiv.Perm (Fin 2), a * b = b * a := by decide

private lemma perm_fin3_sign_ker_comm :
    ∀ a b : Equiv.Perm (Fin 3), Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 → a * b = b * a := by
  decide

private lemma isSolvable_perm_fin2 : Group.IsSolvable (Equiv.Perm (Fin 2)) := by
  letI : CommGroup (Equiv.Perm (Fin 2)) := { (inferInstance : Group (Equiv.Perm (Fin 2))) with
    mul_comm := perm_fin2_comm }
  infer_instance

private lemma isSolvable_sign_ker_fin3 : Group.IsSolvable (Equiv.Perm.sign (α := Fin 3)).ker := by
  letI : CommGroup (Equiv.Perm.sign (α := Fin 3)).ker :=
    { (inferInstance : Group (Equiv.Perm.sign (α := Fin 3)).ker) with
      mul_comm := fun a b => Subtype.ext (perm_fin3_sign_ker_comm a.1 b.1 a.2 b.2) }
  infer_instance

private lemma isSolvable_perm_fin3 : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  haveI : Group.IsSolvable (Equiv.Perm.sign (α := Fin 3)).ker := isSolvable_sign_ker_fin3
  exact Group.isSolvable_of_ker_le_range
    (Equiv.Perm.sign (α := Fin 3)).ker.subtype
    (Equiv.Perm.sign (α := Fin 3))
    (by rw [Subgroup.range_subtype])

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro X _ p q r hp hns
  have hge5 : 5 ≤ Fintype.card X := by
    by_contra hlt5
    have hcases : Fintype.card X = 2 ∨ Fintype.card X = 3 := by
      have hp2 : 2 ≤ Fintype.card X := hp.two_le
      have hne4 : Fintype.card X ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
      omega
    rcases hcases with h2 | h3
    · have e : X ≃ Fin 2 := Fintype.equivFinOfCardEq h2
      haveI : Group.IsSolvable (Equiv.Perm (Fin 2)) := isSolvable_perm_fin2
      let φ : Equiv.Perm X →* Equiv.Perm (Fin 2) :=
        { toFun := e.permCongr
          map_one' := by ext x; simp [Equiv.permCongr]
          map_mul' := fun a b => by ext x; simp [Equiv.permCongr] }
      haveI : Group.IsSolvable (Equiv.Perm X) :=
        Group.isSolvable_of_isSolvable_injective (f := φ) e.permCongr.injective
      exact hns inferInstance
    · have e : X ≃ Fin 3 := Fintype.equivFinOfCardEq h3
      haveI : Group.IsSolvable (Equiv.Perm (Fin 3)) := isSolvable_perm_fin3
      let φ : Equiv.Perm X →* Equiv.Perm (Fin 3) :=
        { toFun := e.permCongr
          map_one' := by ext x; simp [Equiv.permCongr]
          map_mul' := fun a b => by ext x; simp [Equiv.permCongr] }
      haveI : Group.IsSolvable (Equiv.Perm X) :=
        Group.isSolvable_of_isSolvable_injective (f := φ) e.permCongr.injective
      exact hns inferInstance
  refine ⟨hge5, ?_⟩
  exact hp.odd_of_ne_two (by omega)
