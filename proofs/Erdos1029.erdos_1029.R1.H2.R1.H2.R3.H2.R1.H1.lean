import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3_H2_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro s
  dsimp only
  refine ⟨0, 1, 0, fun _ => ⊥, fun _ => 1, ∅, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ => by norm_num, by simp,
    fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ h => (Finset.notMem_empty _ h).elim, ?_⟩
  intro _ _
  have hempty : {S : Finset (Fin (0 * (2 * (2 * s + 1) * 2 ^ (2 * s + 1)) + 0)) |
      (⊥ : SimpleGraph _).IsNClique (2 * (2 * s + 1)) S ∨
      (⊥ : SimpleGraph _)ᶜ.IsNClique (2 * (2 * s + 1)) S} = ∅ := by
    ext S
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro hS
    have hcard : S.card = 2 * (2 * s + 1) := by
      rcases hS with h | h <;> exact h.2
    have hle : S.card ≤ Fintype.card (Fin (0 * (2 * (2 * s + 1) * 2 ^ (2 * s + 1)) + 0)) :=
      Finset.card_le_univ S
    rw [Fintype.card_fin] at hle
    omega
  rw [hempty, Set.ncard_empty]
