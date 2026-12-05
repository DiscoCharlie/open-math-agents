import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R1

theorem OMA.solution :
    OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R1.H1 := by
  classical
  intro V _ G hcf hlo hhi hindep
  have hnb_indep : ∀ v : V, G.IsIndepSet (G.neighborSet v) := by
    intro v x hx y hy hxy hadj
    have hvx : G.Adj v x := hx
    have hvy : G.Adj v y := hy
    have hclq : G.IsNClique 3 ({v, x, y} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact hvx
        · exact hvy
        · exact hvx.symm
        · exact (hab rfl).elim
        · exact hadj
        · exact hvy.symm
        · exact hadj.symm
        · exact (hab rfl).elim
      · have hvx_ne : v ≠ x := G.ne_of_adj hvx
        have hvy_ne : v ≠ y := G.ne_of_adj hvy
        rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
        simp [hvx_ne, hvy_ne]
    exact hcf {v, x, y} hclq
  constructor
  · have hpos : 0 < Fintype.card V := by
      by_contra h0
      have hcard0 : Fintype.card V = 0 := by omega
      rw [hcard0] at hlo hhi
      omega
    obtain ⟨v0⟩ := Fintype.card_pos_iff.mp hpos
    have hge3 : 3 ≤ Fintype.card V := by
      have hs : G.IsIndepSet ({v0} : Set V) := Set.pairwise_singleton v0 _
      have h1 := hindep {v0} hs
      rw [Set.ncard_singleton] at h1
      omega
    by_contra hlt6
    have hpair_adj : ∀ x y : V, x ≠ y → G.Adj x y := by
      intro x y hxy
      by_contra hnadj
      have hind : G.IsIndepSet ({x, y} : Set V) := by
        intro a ha b hb hab hadj
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · exact hnadj hadj
        · exact hnadj hadj.symm
        · exact hab rfl
      have h1 := hindep {x, y} hind
      rw [Set.ncard_pair hxy] at h1
      omega
    have hlt2 : 2 < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨a, _, b, _, c, _, hab, hac, hbc⟩ := Finset.two_lt_card.mp hlt2
    have hclq : G.IsNClique 3 ({a, b, c} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        exact hpair_adj x y hxy
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
        simp [hab, hac]
    exact hcf {a, b, c} hclq
  · intro v
    have hset : (((Finset.univ : Finset V).filter (G.Adj v) : Finset V) : Set V) = G.neighborSet v := by
      ext u
      simp [SimpleGraph.mem_neighborSet]
    have hcard_eq : ((Finset.univ : Finset V).filter (G.Adj v)).card = (G.neighborSet v).ncard := by
      rw [← hset, Set.ncard_coe_finset]
    rw [hcard_eq]
    exact hindep (G.neighborSet v) (hnb_indep v)
