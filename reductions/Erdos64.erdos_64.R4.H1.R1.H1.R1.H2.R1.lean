import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H1_R1

namespace OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1_H2_R1

open SimpleGraph
open scoped Classical

def H1 : Prop :=
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    21 ≤ n → G.edgeFinset.card = 2 * n →
    G.Connected → (∀ v, G.degree v = 4) → (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    ∃ k : ℕ, 4 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G) →
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = 4) → (¬ cycleGraph 4 ⊑ H) → (¬ cycleGraph 8 ⊑ H) →
    21 ≤ Fintype.card W → ∃ k : ℕ, 4 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    21 ≤ n → G.edgeFinset.card = 2 * n →
    G.Connected → (∀ v, G.degree v = 4) → (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    ∃ k : ℕ, 4 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1_H2_R1
