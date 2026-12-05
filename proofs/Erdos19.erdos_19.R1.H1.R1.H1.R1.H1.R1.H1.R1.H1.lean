import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1_H1_R1

open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n L hinter hcov
  have hbi : L.biUnion (fun a => a.offDiag) = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨i, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, _, _, _, hij⟩; exact hij
    · intro hij
      rcases hcov i j hij with ⟨a, ha, hi, hj⟩
      exact ⟨a, ha, hi, hj, hij⟩
  have hdisj : (L : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a.offDiag) := by
    intro a ha b hb hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    rw [Finset.mem_offDiag] at hpa hpb
    have hsub : ({p.1, p.2} : Finset (Fin n)) ⊆ a ∩ b := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_inter]
      rcases hx with rfl | rfl
      · exact ⟨hpa.1, hpb.1⟩
      · exact ⟨hpa.2.1, hpb.2.1⟩
    have h2 : 2 ≤ (a ∩ b).card := by
      have hpair : ({p.1, p.2} : Finset (Fin n)).card = 2 := Finset.card_pair hpa.2.2
      exact hpair ▸ Finset.card_le_card hsub
    have h1 := hinter a ha b hb hab
    omega
  have hcard_eq : (L.biUnion (fun a => a.offDiag)).card =
      ((Finset.univ : Finset (Fin n)).offDiag).card := congr_arg Finset.card hbi
  rw [Finset.card_biUnion hdisj] at hcard_eq
  have hoff : ∀ s : Finset (Fin n), s.offDiag.card = s.card * (s.card - 1) := fun s => by
    rw [Finset.offDiag_card]
    cases h : s.card with
    | zero => simp
    | succ k => simp [Nat.mul_sub_left_distrib, mul_add, add_mul]
  simp_rw [hoff] at hcard_eq
  simpa [Finset.card_univ, Fintype.card_fin] using hcard_eq
