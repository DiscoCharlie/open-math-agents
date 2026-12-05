import OMAReductions.R_Erdos552_erdos_552_parts_ii_R2_H2_R1

open SimpleGraph

namespace OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, ∃ j : ℕ, k ≤ 2 ^ j

def H2 : Prop :=
  ∀ j : ℕ, ∃ N : ℕ, 2 ^ j ≤ N.sqrt ∧
    ∀ (S : SimpleGraph (Fin N)) [DecidableRel S.Adj], ¬ (cycleGraph 4).IsContained S →
      (∀ x y, x ≠ y → ¬ S.Adj x y →
        ∃ a b, a ≠ y ∧ b ≠ x ∧ S.Adj x a ∧ S.Adj a b ∧ S.Adj b y) →
      ∃ v, S.degree v + 2 ^ j ≤ N.sqrt

theorem main : H1 → H2 → OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1.H2 := by
  intro h1 h2 k
  rcases h1 k with ⟨j, hj⟩
  rcases h2 j with ⟨N, hN, hbody⟩
  refine ⟨N, le_trans hj hN, fun S _ hc4 hdiam => ?_⟩
  rcases hbody S hc4 hdiam with ⟨v, hv⟩
  exact ⟨v, by omega⟩

end OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1
