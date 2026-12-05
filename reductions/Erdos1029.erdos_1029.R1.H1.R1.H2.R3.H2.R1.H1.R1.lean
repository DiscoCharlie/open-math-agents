import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1

open SimpleGraph Finset
open scoped BigOperators

namespace OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ N : ℕ, ∃ s : ℕ,
    let k := 2 * (2 * s)
    let n := 0 * (k * 2 ^ (2 * s))
    N ≤ s ∧ ∃ G : SimpleGraph (Fin n),
      ∀ S : Finset (Fin n), ¬ (G.IsNClique k S ∨ Gᶜ.IsNClique k S)

def H2 : Prop :=
  ∀ a N : ℕ, 1 ≤ a → 1 ≤ N → ∃ s : ℕ,
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    N ≤ s ∧ ∃ G : SimpleGraph (Fin n),
      ∀ S : Finset (Fin n), ¬ (G.IsNClique k S ∨ Gᶜ.IsNClique k S)

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1.H1 := by
  intro h1 h2
  intro a N
  by_cases ha : a = 0
  · subst ha; exact h1 N
  · rcases h2 a (max N 1) (Nat.one_le_iff_ne_zero.mpr ha) (le_max_right N 1) with ⟨s, hs, hG⟩
    exact ⟨s, le_trans (le_max_left N 1) hs, hG⟩

end OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1_H1_R1
