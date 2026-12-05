import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1

open SimpleGraph

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ (X : Type) [Fintype X] (p q r : Equiv.Perm X),
    (Fintype.card X).Prime →
    ¬ Group.IsSolvable (Subgroup.closure ({p, q, r} : Set (Equiv.Perm X))) →
    5 ≤ Fintype.card X ∧ Odd (Fintype.card X)

def H2 : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (p q r : Equiv.Perm X),
    (Fintype.card X).Prime → 5 ≤ Fintype.card X → Odd (Fintype.card X) →
    ¬ Group.IsSolvable (Subgroup.closure ({p, q, r} : Set (Equiv.Perm X))) →
    let K := SimpleGraph.fromRel (fun u v : Fin 4 × X =>
      (u.1 = 0 ∧ v.1 ≠ 0 ∧ v.2 = u.2) ∨
      (u.1 = 1 ∧ v.1 = 2 ∧ v.2 = p u.2) ∨
      (u.1 = 2 ∧ v.1 = 3 ∧ v.2 = q u.2) ∨
      (u.1 = 3 ∧ v.1 = 1 ∧ v.2 = r u.2))
    K.Connected → ¬ K.IsBipartite → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ K

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 X _ _ p q r hp hns
  rcases h1 X p q r hp hns with ⟨h5, hodd⟩
  exact h2 X p q r hp h5 hodd hns

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H3_R1
