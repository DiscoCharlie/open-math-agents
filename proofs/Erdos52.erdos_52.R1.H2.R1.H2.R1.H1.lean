import OMAReductions.R_Erdos52_erdos_52_R1_H2_R1_H2_R1

open Finset
open scoped Pointwise

theorem OMA.solution :
    OMA.R_Erdos52_erdos_52_R1_H2_R1_H2_R1.H1 := by
  intro m S M hm hadd hen
  have hS2 : 2 ≤ S.card := by
    by_contra hlt
    have hcases : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcases with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      subst h0
      have he0 : addEnergy (∅ : Finset ℤ) ∅ = 0 := by simp [addEnergy]
      have hmin0 : min (addEnergy (∅ : Finset ℤ) ∅) (mulEnergy (∅ : Finset ℤ) ∅) = 0 := by
        rw [he0, Nat.zero_min]
      rw [hmin0, zero_pow (by omega : m ≠ 0)] at hen
      omega
    · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
      have he1 : addEnergy ({a} : Finset ℤ) {a} = 1 := by
        simp [addEnergy, Finset.filter_singleton]
      have hmin1 : min (addEnergy ({a} : Finset ℤ) {a}) (mulEnergy {a} {a}) ≤ 1 := by
        rw [he1]
        exact min_le_left _ _
      have hpow : (min (addEnergy ({a} : Finset ℤ) {a}) (mulEnergy {a} {a})) ^ m ≤ 1 :=
        le_trans (Nat.pow_le_pow_left hmin1 m) (by simp)
      simp only [Finset.card_singleton, one_pow] at hen
      omega
  refine ⟨hS2, ?_⟩
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hne
  let b := S.max' hne
  have ha : a ∈ S := Finset.min'_mem S hne
  have hb : b ∈ S := Finset.max'_mem S hne
  have hab : a < b := by
    have hle : a ≤ b := Finset.min'_le S b hb
    have hne_ab : a ≠ b := by
      intro heq
      have hsub : S ⊆ {a} := by
        intro x hx
        rw [Finset.mem_singleton]
        have h1 : a ≤ x := Finset.min'_le S x hx
        have h2 : x ≤ b := Finset.le_max' S x hx
        omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hc
      omega
    omega
  have hsub3 : ({a + a, a + b, b + b} : Finset ℤ) ⊆ S + S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.add_mem_add ha ha
    · exact Finset.add_mem_add ha hb
    · exact Finset.add_mem_add hb hb
  have hcard3 : ({a + a, a + b, b + b} : Finset ℤ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (by omega : a + b ≠ b + b)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h3le : 3 ≤ (S + S).card := hcard3 ▸ Finset.card_le_card hsub3
  omega
