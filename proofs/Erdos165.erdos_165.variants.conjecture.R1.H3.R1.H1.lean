import OMAReductions.R_Erdos165_erdos_165_variants_conjecture_R1_H3_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos165_erdos_165_variants_conjecture_R1_H3_R1.H1 := by
  intro n G hmax
  refine ⟨hmax.prop, ?_⟩
  intro u v huv hnadj
  by_contra hno
  push_neg at hno
  let G' : SimpleGraph (Fin n) := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hcf : G'.CliqueFree 3 := by
    intro s hs
    rcases Finset.card_eq_three.mp hs.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hG'_ab : G'.Adj a b := hs.1 (by simp) (by simp) hab
    have hG'_ac : G'.Adj a c := hs.1 (by simp) (by simp) hac
    have hG'_bc : G'.Adj b c := hs.1 (by simp) (by simp) hbc
    have hnew : ∀ {x y : Fin n}, G'.Adj x y → G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
      intro x y hxy
      rcases hxy with h | h
      · exact Or.inl h
      · right
        have hmem : s(x, y) = s(u, v) := by simpa [SimpleGraph.fromEdgeSet_adj] using h.1
        rwa [Sym2.eq_iff] at hmem
    have hnotG : ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
      rintro ⟨h1, h2, h3⟩
      apply hmax.prop {a, b, c}
      refine ⟨?_, Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩⟩
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact h1
      · exact h2
      · exact h1.symm
      · exact (hxy rfl).elim
      · exact h3
      · exact h2.symm
      · exact h3.symm
      · exact (hxy rfl).elim
    rcases hnew hG'_ab with h1 | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · rcases hnew hG'_ac with h2 | ⟨ha2, hc2⟩ | ⟨ha2, hc2⟩
      · rcases hnew hG'_bc with h3 | ⟨hb3, hc3⟩ | ⟨hb3, hc3⟩
        · exact hnotG ⟨h1, h2, h3⟩
        · exact hno a (hb3 ▸ h1.symm) (hc3 ▸ h2.symm)
        · exact hno a (hc3 ▸ h2.symm) (hb3 ▸ h1.symm)
      · rcases hnew hG'_bc with h3 | ⟨hb3, hc3⟩ | ⟨hb3, hc3⟩
        · exact hno b (ha2 ▸ h1) (hc2 ▸ h3.symm)
        · exact hab (ha2.trans hb3.symm)
        · exact hbc (hb3.trans hc2.symm)
      · rcases hnew hG'_bc with h3 | ⟨hb3, hc3⟩ | ⟨hb3, hc3⟩
        · exact hno b (hc2 ▸ h3.symm) (ha2 ▸ h1)
        · exact hbc (hb3.trans hc2.symm)
        · exact hab (ha2.trans hb3.symm)
    · rcases hnew hG'_ac with h2 | ⟨_, hc2⟩ | ⟨ha2, _⟩
      · rcases hnew hG'_bc with h3 | ⟨hb3, _⟩ | ⟨_, hc3⟩
        · exact hno c (ha1 ▸ h2) (hb1 ▸ h3)
        · exact huv (hb3.symm.trans hb1)
        · exact hac (ha1.trans hc3.symm)
      · exact hbc (hb1.trans hc2.symm)
      · exact huv (ha1.symm.trans ha2)
    · rcases hnew hG'_ac with h2 | ⟨ha2, _⟩ | ⟨_, hc2⟩
      · rcases hnew hG'_bc with h3 | ⟨_, hc3⟩ | ⟨hb3, _⟩
        · exact hno c (hb1 ▸ h3) (ha1 ▸ h2)
        · exact hac (ha1.trans hc3.symm)
        · exact huv (hb1.symm.trans hb3)
      · exact huv (ha2.symm.trans ha1)
      · exact hbc (hb1.trans hc2.symm)
  have hle : G' ≤ G := hmax.le_of_ge hcf le_sup_left
  have hadj' : G'.Adj u v := Or.inr ⟨by simp, huv⟩
  exact hnadj (hle hadj')
