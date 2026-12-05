import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R1_H2_R1

open SimpleGraph Finset

theorem OMA.solution :
    OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨1, fun s hs => ?_⟩
  dsimp only
  refine ⟨0, 1, 0, 0, fun _ => ⊥, ∅, fun i => i.elim0, fun i => i.elim0, 0, ?_, le_rfl, ?_, ?_, ?_, ?_⟩
  · omega
  · norm_num
  · intro i hi; simp at hi
  · intro i hi; simp at hi
  · intro ω _
    have hempty : {S : Finset (Fin (0 * (2 * (2 * s) * 2 ^ (2 * s)) + 0)) |
        (⊥ : SimpleGraph _).IsNClique (2 * (2 * s)) S ∨
        (⊥ : SimpleGraph _)ᶜ.IsNClique (2 * (2 * s)) S} = ∅ := by
      ext S
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_or]
      constructor
      · intro h
        have hc := h.2
        have hle : S.card ≤ 0 := by simpa using Finset.card_le_univ S
        omega
      · intro h
        have hc := h.2
        have hle : S.card ≤ 0 := by simpa using Finset.card_le_univ S
        omega
    rw [hempty, Set.ncard_empty]
