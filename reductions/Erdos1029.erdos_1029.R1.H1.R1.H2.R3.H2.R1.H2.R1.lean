import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1

open SimpleGraph Finset
open scoped BigOperators

namespace OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1_H2_R1

def H1 : Prop :=
  let good (s : ℕ) : Prop :=
    let k := 2 * (2 * s)
    let n := 0 * (k * 2 ^ (2 * s))
    ∃ G : SimpleGraph (Fin n),
      ∀ S : Finset (Fin n), ¬ (G.IsNClique k S ∨ Gᶜ.IsNClique k S)
  ∃ N : ℕ, ∀ s : ℕ, N ≤ s → good s → good (s + 1) ∨ good (s + 2)

def H2 : Prop :=
  ∀ a : ℕ, 1 ≤ a →
    let good (s : ℕ) : Prop :=
      let k := 2 * (2 * s)
      let n := a * (k * 2 ^ (2 * s))
      ∃ G : SimpleGraph (Fin n),
        ∀ S : Finset (Fin n), ¬ (G.IsNClique k S ∨ Gᶜ.IsNClique k S)
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → good s → good (s + 1) ∨ good (s + 2)

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 a
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact h1
  · exact h2 a ha

end OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1_H2_R1
