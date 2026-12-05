import OMAReductions.R_Erdos713_erdos_713_parts_i_R2_H1_R1_H2_R1

/-!
# Proof of `Erdos713.erdos_713.parts.i.R2.H1.R1.H2.R1.H1`

Proves that every bipartite graph on `Fin 5` with `6 ≤ |E|` and `4 * |E| ≤ 25` is isomorphic
to `completeBipartiteGraph (Fin 2) (Fin 3)`.
-/

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

open SimpleGraph in
theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R2_H1_R1_H2_R1.H1 := by
  classical
  intro G _ hbip hge hle
  have hE6 : G.edgeFinset.card = 6 := by omega
  obtain ⟨col⟩ := hbip
  let A₀ : Finset (Fin 5) := Finset.univ.filter fun v => col v = 0
  let B₀ : Finset (Fin 5) := Finset.univ.filter fun v => col v = 1
  have hAB_sum : A₀.card + B₀.card = 5 := by
    have hpart : ∀ v : Fin 5, col v = 0 ∨ col v = 1 := fun v => fin2_eq_zero_or_one (col v)
    have hdisj : Disjoint A₀ B₀ := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      simp only [A₀, B₀, Finset.mem_filter] at hvA hvB
      rw [hvA.2] at hvB; exact zero_ne_one hvB.2
    have hunion : A₀ ∪ B₀ = Finset.univ := by
      ext v
      simp only [A₀, B₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hpart v
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  -- Count cross edges in A₀ ×ˢ B₀
  let E_AB : Finset (Fin 5 × Fin 5) := (A₀ ×ˢ B₀).filter fun p => G.Adj p.1 p.2
  have hE_eq : E_AB.card = G.edgeFinset.card := by
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [E_AB, Finset.mem_filter] at hp
      exact (SimpleGraph.mem_edgeFinset).mpr hp.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [E_AB, A₀, B₀, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · rw [h1, hp₂.1.2] at hp₁; exact absurd hp₁.1.1 (one_ne_zero)
    · intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        have huv : G.Adj u v := (SimpleGraph.mem_edgeFinset).mp he
        have hne : col u ≠ col v := col.valid huv
        have hu01 : col u = 0 ∨ col u = 1 := fin2_eq_zero_or_one (col u)
        have hv01 : col v = 0 ∨ col v = 1 := fin2_eq_zero_or_one (col v)
        rcases hu01 with hu0 | hu1
        · have hv1 : col v = 1 := by rcases hv01 with h | h; exact (hne (hu0.trans h.symm)).elim; exact h
          exact ⟨(u, v), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩⟩, huv⟩, rfl⟩
        · have hv0 : col v = 0 := by rcases hv01 with h | h; exact h; exact (hne (hu1.trans h.symm)).elim
          exact ⟨(v, u), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩⟩, huv.symm⟩, Sym2.eq_swap⟩
  have hE_le : 6 ≤ A₀.card * B₀.card := by
    have hsub : E_AB ⊆ A₀ ×ˢ B₀ := Finset.filter_subset _ _
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_product, hE_eq, hE6] at hcard
    exact hcard
  have hsizes : (A₀.card = 2 ∧ B₀.card = 3) ∨ (A₀.card = 3 ∧ B₀.card = 2) := by
    have hcases : A₀.card = 0 ∨ A₀.card = 1 ∨ A₀.card = 2 ∨ A₀.card = 3 ∨
        A₀.card = 4 ∨ A₀.card = 5 := by omega
    rcases hcases with h | h | h | h | h | h
    · exfalso; rw [h] at hE_le; omega
    · exfalso; have hB4 : B₀.card = 4 := by omega
      rw [h, hB4] at hE_le; omega
    · exact Or.inl ⟨h, by omega⟩
    · exact Or.inr ⟨h, by omega⟩
    · exfalso; have hB1 : B₀.card = 1 := by omega
      rw [h, hB1] at hE_le; omega
    · exfalso; have hB0 : B₀.card = 0 := by omega
      rw [h, hB0] at hE_le; omega
  have hprod6 : A₀.card * B₀.card = 6 := by
    rcases hsizes with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  have hfull : E_AB = A₀ ×ˢ B₀ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (by rw [Finset.card_product, hprod6, hE_eq, hE6])
  have hall_adj : ∀ u v : Fin 5, G.Adj u v ↔ col u ≠ col v := by
    intro u v
    constructor
    · exact fun h => col.valid h
    · intro hne
      have hu01 : col u = 0 ∨ col u = 1 := fin2_eq_zero_or_one (col u)
      have hv01 : col v = 0 ∨ col v = 1 := fin2_eq_zero_or_one (col v)
      rcases hu01 with hu0 | hu1
      · have hv1 : col v = 1 := by rcases hv01 with h | h; exact (hne (hu0.trans h.symm)).elim; exact h
        have hmem : (u, v) ∈ E_AB := by
          rw [hfull]
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩⟩
        exact (Finset.mem_filter.mp hmem).2
      · have hv0 : col v = 0 := by rcases hv01 with h | h; exact h; exact (hne (hu1.trans h.symm)).elim
        have hmem : (v, u) ∈ E_AB := by
          rw [hfull]
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩⟩
        exact (Finset.mem_filter.mp hmem).2.symm
  -- Orient the coloring so class 0 has size 2 and class 1 has size 3
  have hex_orient : ∃ c : Fin 5 → Fin 2,
      (∀ u v, G.Adj u v ↔ c u ≠ c v) ∧
      (Finset.univ.filter fun v => c v = 0).card = 2 ∧
      (Finset.univ.filter fun v => c v = 1).card = 3 := by
    rcases hsizes with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact ⟨col, hall_adj, hA, hB⟩
    · refine ⟨fun v => if col v = 0 then 1 else 0, ?_, ?_, ?_⟩
      · intro u v
        rw [hall_adj u v]
        rcases fin2_eq_zero_or_one (col u) with hu | hu <;>
          rcases fin2_eq_zero_or_one (col v) with hv | hv <;> simp [hu, hv]
      · convert hB using 2; ext v; rcases fin2_eq_zero_or_one (col v) with h | h <;> simp [B₀, h]
      · convert hA using 2; ext v; rcases fin2_eq_zero_or_one (col v) with h | h <;> simp [A₀, h]
  rcases hex_orient with ⟨c, hc_adj, hA2, hB3⟩
  let A : Finset (Fin 5) := Finset.univ.filter fun v => c v = 0
  let B : Finset (Fin 5) := Finset.univ.filter fun v => c v = 1
  have eA : {v : Fin 5 // c v = 0} ≃ Fin 2 := by
    refine Fintype.equivFinOfCardEq ?_
    rw [Fintype.card_subtype]
    exact hA2
  have eB : {v : Fin 5 // c v = 1} ≃ Fin 3 := by
    refine Fintype.equivFinOfCardEq ?_
    rw [Fintype.card_subtype]
    exact hB3
  let eSum : Fin 5 ≃ {v : Fin 5 // c v = 0} ⊕ {v : Fin 5 // c v = 1} :=
    { toFun := fun v => if h : c v = 0 then Sum.inl ⟨v, h⟩
        else Sum.inr ⟨v, (fin2_eq_zero_or_one (c v)).resolve_left h⟩
      invFun := fun s => match s with | Sum.inl x => x.1 | Sum.inr y => y.1
      left_inv := fun v => by by_cases h : c v = 0 <;> simp [h]
      right_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr y =>
          have hne : c y.1 ≠ 0 := by rw [y.2]; exact one_ne_zero
          simp [hne] }
  let e : Fin 5 ≃ Fin 2 ⊕ Fin 3 := eSum.trans (Equiv.sumCongr eA eB)
  refine ⟨⟨e, ?_⟩⟩
  intro u v
  rw [hc_adj u v]
  dsimp [e, eSum]
  by_cases hu : c u = 0 <;> by_cases hv : c v = 0
  · simp [hu, hv, completeBipartiteGraph]
  · have hv1 : c v = 1 := (fin2_eq_zero_or_one (c v)).resolve_left hv
    simp [hu, hv1, completeBipartiteGraph]
  · have hu1 : c u = 1 := (fin2_eq_zero_or_one (c u)).resolve_left hu
    simp [hv, hu1, completeBipartiteGraph]
  · have hu1 : c u = 1 := (fin2_eq_zero_or_one (c u)).resolve_left hu
    have hv1 : c v = 1 := (fin2_eq_zero_or_one (c v)).resolve_left hv
    simp [hu1, hv1, completeBipartiteGraph]
