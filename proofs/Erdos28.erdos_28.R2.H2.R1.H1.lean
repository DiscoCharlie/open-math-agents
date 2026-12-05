import OMAReductions.R_Erdos28_erdos_28_R2_H2_R1

open Filter AdditiveCombinatorics Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R2_H2_R1.H1 := by
  intro B h1 hdense
  constructor
  · rw [sumRep_def] at h1
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < ({p ∈ Finset.HasAntidiagonal.antidiagonal 1 | p.1 ∈ B ∧ p.2 ∈ B}).card)
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases hp with ⟨hsum, hp1, hp2⟩
    have hcase : p.1 = 1 ∨ p.2 = 1 := by omega
    rcases hcase with h | h
    · exact h ▸ hp1
    · exact h ▸ hp2
  · obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hdense
    exact ⟨max N₁ 1, le_max_right _ _, fun N hN => hN₁ N (le_trans (le_max_left _ _) hN)⟩
