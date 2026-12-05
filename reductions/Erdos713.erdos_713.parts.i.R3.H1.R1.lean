import OMAReductions.R_Erdos713_erdos_713_parts_i_R3

namespace OMA.R_Erdos713_erdos_713_parts_i_R3_H1_R1

open Filter SimpleGraph Finset
open scoped Classical Topology Sym2

def H1 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)),
    G.IsBipartite → ¬ G.IsAcyclic →
    4 ≤ q ∧ 4 ≤ G.edgeFinset.card

def H2 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)),
    4 ≤ q → 4 ≤ G.edgeFinset.card →
    G.IsBipartite →
    (∀ v, ¬ G.IsIsolated v) → G.Connected → ¬ G.IsAcyclic →
    Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / n) atTop atTop →
    ∃ α c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / (n : ℝ) ^ α) atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R3.H1 := by
  intro h1 h2 q G hbip _ hiso hconn hnotac htend
  rcases h1 q G hbip hnotac with ⟨hq4, he4⟩
  exact h2 q G hq4 he4 hbip hiso hconn hnotac htend

end OMA.R_Erdos713_erdos_713_parts_i_R3_H1_R1
