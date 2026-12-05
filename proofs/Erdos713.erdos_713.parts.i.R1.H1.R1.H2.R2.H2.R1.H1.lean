import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R2_H2_R1

open SimpleGraph Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro r J hbip hconn hdeg hnoK22
  obtain ⟨c⟩ := hbip
  obtain ⟨v0⟩ := hconn.nonempty
  let A : Finset (Fin r) := Finset.univ.filter fun v => c v = 0
  let B : Finset (Fin r) := Finset.univ.filter fun v => c v ≠ 0
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hA hB
    exact (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp hA).2
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (c v = 0)
  have hAB_card : A.card + B.card = r := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hnb_A : ∀ u ∈ A, J.neighborFinset u ⊆ B := by
    intro u hu w hw
    have hadj := (J.mem_neighborFinset u w).mp hw
    have hne := c.valid hadj
    have hu0 : c u = 0 := (Finset.mem_filter.mp hu).2
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hw0
    exact hne (hu0.trans hw0.symm)
  have hnb_B : ∀ u ∈ B, J.neighborFinset u ⊆ A := by
    intro u hu w hw
    have hadj := (J.mem_neighborFinset u w).mp hw
    have hne := c.valid hadj
    have hu0 : c u ≠ 0 := (Finset.mem_filter.mp hu).2
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    apply Fin.ext
    have h1 := (c u).isLt
    have h2 := (c w).isLt
    have h3 : (c u).val ≠ (c w).val := fun h => hne (Fin.ext h)
    have h4 : (c u).val ≠ 0 := fun h => hu0 (Fin.ext h)
    omega
  have hA_ge2 : 2 ≤ A.card := by
    by_cases hv0 : v0 ∈ B
    · have h := Finset.card_le_card (hnb_B v0 hv0)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h
      have := hdeg v0; omega
    · have hv0A : v0 ∈ A := by
        have := Finset.mem_union.mp (hunion ▸ Finset.mem_univ v0)
        exact this.resolve_right hv0
      have hBpos : 0 < B.card := by
        have h := Finset.card_le_card (hnb_A v0 hv0A)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h
        have := hdeg v0; omega
      obtain ⟨w, hwB⟩ := Finset.card_pos.mp hBpos
      have h := Finset.card_le_card (hnb_B w hwB)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h
      have := hdeg w; omega
  have hB_ge2 : 2 ≤ B.card := by
    obtain ⟨w, hwA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have h := Finset.card_le_card (hnb_A w hwA)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h
    have := hdeg w; omega
  have hr4 : 4 ≤ r := by omega
  have hr_ne4 : r ≠ 4 := by
    intro hr4eq
    have hA2 : A.card = 2 := by omega
    have hB2 : B.card = 2 := by omega
    have hcomplete : ∀ u ∈ A, ∀ v ∈ B, J.Adj u v := by
      intro u hu v hv
      have hsub := hnb_A u hu
      have hle : B.card ≤ (J.neighborFinset u).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hB2]
        exact hdeg u
      have heq : J.neighborFinset u = B := Finset.eq_of_subset_of_card_le hsub hle
      exact (J.mem_neighborFinset u v).mp (heq ▸ hv)
    let eA : {x : Fin r // x ∈ A} ≃ Fin 2 := Fintype.equivFinOfCardEq (by simp [hA2])
    let eB : {x : Fin r // x ∈ B} ≃ Fin 2 := Fintype.equivFinOfCardEq (by simp [hB2])
    let eSum : Fin r ≃ Fin 2 ⊕ Fin 2 :=
      { toFun := fun x =>
          if hx : x ∈ A then Sum.inl (eA ⟨x, hx⟩)
          else Sum.inr (eB ⟨x, (Finset.mem_union.mp (hunion ▸ Finset.mem_univ x)).resolve_left hx⟩)
        invFun := fun s => Sum.elim (fun i => (eA.symm i).1) (fun j => (eB.symm j).1) s
        left_inv := fun x => by
          by_cases hx : x ∈ A
          · simp [hx]
          · simp [hx]
        right_inv := fun s => by
          cases s with
          | inl i =>
            have hmem : (eA.symm i).1 ∈ A := (eA.symm i).2
            simp [hmem]
          | inr j =>
            have hmemB : (eB.symm j).1 ∈ B := (eB.symm j).2
            have hnotA : (eB.symm j).1 ∉ A := Finset.disjoint_right.mp hdisj hmemB
            simp [hnotA] }
    have hiso : J ≃g completeBipartiteGraph (Fin 2) (Fin 2) :=
      { toEquiv := eSum
        map_rel_iff' := by
          intro x y
          change (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (eSum x) (eSum y) ↔ J.Adj x y
          by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
          · simp [eSum, hx, hy]
            intro hadj
            have h1 := (Finset.mem_filter.mp hx).2
            have h2 := (Finset.mem_filter.mp hy).2
            exact c.valid hadj (h1.trans h2.symm)
          · have hyB : y ∈ B := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ y)).resolve_left hy
            simp [eSum, hx, hy]
            exact hcomplete x hx y hyB
          · have hxB : x ∈ B := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ x)).resolve_left hx
            simp [eSum, hx, hy]
            exact (hcomplete y hy x hxB).symm
          · have hxB : x ∈ B := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ x)).resolve_left hx
            have hyB : y ∈ B := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ y)).resolve_left hy
            simp [eSum, hx, hy]
            intro hadj
            have h1 : (c x).val ≠ 0 := fun h => (Finset.mem_filter.mp hxB).2 (Fin.ext h)
            have h2 : (c y).val ≠ 0 := fun h => (Finset.mem_filter.mp hyB).2 (Fin.ext h)
            have hxlt := (c x).isLt
            have hylt := (c y).isLt
            exact c.valid hadj (Fin.ext (by omega)) }
    exact hnoK22 ⟨hiso⟩
  refine ⟨by omega, ?_⟩
  have hhand := J.sum_degrees_eq_twice_card_edges
  have hsum : 2 * r ≤ ∑ v : Fin r, J.degree v := by
    calc 2 * r = ∑ _v : Fin r, 2 := by simp [mul_comm]
      _ ≤ ∑ v : Fin r, J.degree v := Finset.sum_le_sum fun v _ => hdeg v
  omega
