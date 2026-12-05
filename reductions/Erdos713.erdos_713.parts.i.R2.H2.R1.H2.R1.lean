import OMAReductions.R_Erdos713_erdos_713_parts_i_R2_H2_R1

open Filter SimpleGraph Finset
open scoped Topology Sym2

namespace OMA.R_Erdos713_erdos_713_parts_i_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)),
    G.IsBipartite → (∀ v, ¬ G.IsIsolated v) → ¬ G.Connected → ¬ G.IsAcyclic →
    6 ≤ q

def H2 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)),
    6 ≤ q → G.IsBipartite → (∃ v a b : Fin q, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ v, ¬ G.IsIsolated v) → ¬ G.Connected → ¬ G.IsAcyclic →
    (¬ ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / n) atTop (𝓝 c)) →
    ∃ α c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / (n : ℝ) ^ α) atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R2_H2_R1.H2 := by
  intro h1 h2
  intro q G _ hbip hdeg hiso hconn hacyc hlin
  exact h2 q G (h1 q G hbip hiso hconn hacyc) hbip hdeg hiso hconn hacyc hlin

end OMA.R_Erdos713_erdos_713_parts_i_R2_H2_R1_H2_R1
