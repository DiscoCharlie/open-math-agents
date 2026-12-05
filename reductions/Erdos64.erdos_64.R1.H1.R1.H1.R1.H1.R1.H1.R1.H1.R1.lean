import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H1_R1

open SimpleGraph Equiv Equiv.Perm

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → (∀ u, G.degree u = 3) →
    (¬ ∃ c : V → Fin 4, (∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) ∧
      ∀ u i, i ≠ c u → ∃! v, G.Adj u v ∧ c v = i) →
    6 ≤ Fintype.card V ∧ Even (Fintype.card V)

def H2 : Prop :=
  let C {U : Type} (J : SimpleGraph U) [Fintype U] [DecidableRel J.Adj] :=
    J.Connected ∧ (∀ u, J.degree u = 3) ∧ (∀ ⦃u v⦄, J.Adj u v → ¬ J.IsBridge s(u, v)) ∧
    ¬ J.IsBipartite ∧ ¬ ∃ c : U → Fin 4, (∀ ⦃u v⦄, J.Adj u v → c u ≠ c v) ∧
      ∀ u i, i ≠ c u → ∃! v, J.Adj u v ∧ c v = i
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    6 ≤ Fintype.card V → Even (Fintype.card V) → C G →
    (¬ ∃ (W : Type) (B : SimpleGraph W) (_ : Fintype W) (_ : DecidableRel B.Adj),
      C B ∧ Fintype.card W < Fintype.card V ∧
      ∃ (d : ℕ) (M : Subgroup (Perm (Fin d))) (l : (W × Fin d) ↪ V),
        2 ≤ d ∧ MulAction.IsPretransitive M (Fin d) ∧
        (d = 4 ∨ d = 8 ∨ ∃ r : ℕ, d = 2 ^ r ∧ ∀ g : M,
          ∃ K : Subgroup M, g ∈ K ∧ Group.IsSolvable K ∧ MulAction.IsPretransitive K (Fin d)) ∧
        ∀ u v, B.Adj u v → ∃ p : M, ∀ s, G.Adj (l (u, s)) (l (v, p • s))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  dsimp only [H2, OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1] at h2 ⊢
  intro V G _ _ hC hmin
  rcases h1 V G hC.1 hC.2.1 hC.2.2.2.2 with ⟨h6, hev⟩
  exact h2 V G h6 hev hC hmin

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
