import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1_H4_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro L hsize hlin hcov hL3 hcase
  have hsum : (∑ a ∈ L, a.card * (a.card - 1)) = 90 := by
    have hdisj : Set.PairwiseDisjoint (L : Set (Finset (Fin 10))) (fun a => a.offDiag) := by
      intro a ha b hb hab
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpa hpb
      have hpa' := Finset.mem_offDiag.mp hpa
      have hpb' := Finset.mem_offDiag.mp hpb
      have h1 : p.1 ∈ a ∩ b := Finset.mem_inter.mpr ⟨hpa'.1, hpb'.1⟩
      have h2 : p.2 ∈ a ∩ b := Finset.mem_inter.mpr ⟨hpa'.2.1, hpb'.2.1⟩
      have hpair : ({p.1, p.2} : Finset (Fin 10)) ⊆ a ∩ b := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h1
        · rw [Finset.mem_singleton.mp hx]; exact h2
      have hcard := Finset.card_le_card hpair
      rw [Finset.card_pair hpa'.2.2] at hcard
      have hle := hlin a ha b hb hab
      omega
    have hunion : L.biUnion (fun a => a.offDiag) = (Finset.univ : Finset (Fin 10)).offDiag := by
      ext ⟨i, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, _, _, _, hne⟩
        exact hne
      · intro hne
        obtain ⟨e, he, hi, hj⟩ := hcov i j hne
        exact ⟨e, he, hi, hj, hne⟩
    have hcard_union := Finset.card_biUnion hdisj
    rw [hunion, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hcard_union
    have hterm : ∀ a ∈ L, a.offDiag.card = a.card * (a.card - 1) := by
      intro a _
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [Finset.sum_congr rfl hterm] at hcard_union
    omega
  refine ⟨hsum, ?_⟩
  let ex : Finset (Fin 10) → ℕ := fun a => a.card * (a.card - 1) - 2
  have hsplit : 2 * L.card + ∑ a ∈ L, ex a = 90 := by
    have h1 : ∑ a ∈ L, (2 + ex a) = ∑ a ∈ L, a.card * (a.card - 1) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have h2 := hsize a ha
      have hmul : 2 ≤ a.card * (a.card - 1) := by
        have h := Nat.mul_le_mul h2 (by omega : 1 ≤ a.card - 1)
        omega
      dsimp [ex]
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm L.card 2, hsum] at h1
    exact h1
  let L3 := L.filter fun b => 3 ≤ b.card
  have hL3_ge3 : 3 ≤ L3.card := hL3
  have hL3_sub : L3 ⊆ L := Finset.filter_subset _ _
  have hL3_le : ∑ a ∈ L3, ex a ≤ ∑ a ∈ L, ex a := Finset.sum_le_sum_of_subset hL3_sub
  have hex3 : ∀ a ∈ L3, 4 ≤ ex a := by
    intro a ha
    have h3 : 3 ≤ a.card := (Finset.mem_filter.mp ha).2
    have hmul : 6 ≤ a.card * (a.card - 1) := by
      have h := Nat.mul_le_mul h3 (by omega : 2 ≤ a.card - 1)
      omega
    dsimp [ex]
    omega
  have h24 : 24 ≤ ∑ a ∈ L3, ex a := by
    rcases hcase with ⟨_, hL4⟩ | ⟨b, hbL, hb5⟩
    · let L4 := L.filter fun b => b.card = 4
      have hL4_ge2 : 2 ≤ L4.card := hL4
      have hL4_sub : L4 ⊆ L3 := by
        intro a ha
        have h := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨h.1, by omega⟩
      have hsum_split : ∑ a ∈ L3, ex a = ∑ a ∈ L4, ex a + ∑ a ∈ L3 \ L4, ex a := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hL4_sub]
      have h4sum : 10 * L4.card ≤ ∑ a ∈ L4, ex a := by
        calc 10 * L4.card = ∑ _a ∈ L4, 10 := by simp [mul_comm]
          _ ≤ ∑ a ∈ L4, ex a := Finset.sum_le_sum fun a ha => by
              have h := (Finset.mem_filter.mp ha).2
              simp [ex, h]
      have hrest : 4 * (L3 \ L4).card ≤ ∑ a ∈ L3 \ L4, ex a := by
        calc 4 * (L3 \ L4).card = ∑ _a ∈ L3 \ L4, 4 := by simp [mul_comm]
          _ ≤ ∑ a ∈ L3 \ L4, ex a := Finset.sum_le_sum fun a ha =>
              hex3 a (Finset.mem_sdiff.mp ha).1
      have hcard_sdiff : (L3 \ L4).card = L3.card - L4.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hL4_sub]
      have hL4_le_L3 : L4.card ≤ L3.card := Finset.card_le_card hL4_sub
      omega
    · have hb3 : b ∈ L3 := Finset.mem_filter.mpr ⟨hbL, by omega⟩
      have hsum_b : ∑ a ∈ L3, ex a = ex b + ∑ a ∈ L3.erase b, ex a :=
        (Finset.add_sum_erase L3 ex hb3).symm
      have heb : 18 ≤ ex b := by
        have hmul : 20 ≤ b.card * (b.card - 1) := by
          have h := Nat.mul_le_mul hb5 (by omega : 4 ≤ b.card - 1)
          omega
        dsimp [ex]
        omega
      have hrest : 4 * (L3.erase b).card ≤ ∑ a ∈ L3.erase b, ex a := by
        calc 4 * (L3.erase b).card = ∑ _a ∈ L3.erase b, 4 := by simp [mul_comm]
          _ ≤ ∑ a ∈ L3.erase b, ex a := Finset.sum_le_sum fun a ha =>
              hex3 a (Finset.mem_of_mem_erase ha)
      have hcard_er : (L3.erase b).card = L3.card - 1 := Finset.card_erase_of_mem hb3
      omega
  omega
