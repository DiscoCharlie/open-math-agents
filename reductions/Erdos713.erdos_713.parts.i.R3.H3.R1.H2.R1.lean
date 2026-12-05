import OMAReductions.R_Erdos713_erdos_713_parts_i_R3_H3_R1
import Mathlib

/-!
# Greedy Tree-Embedding Linear Bound & Non-Acyclicity Reduction (`Erdos713.parts.i.R3.H3.R1.H2.R1`)

We deepen `OMA.R_Erdos713_erdos_713_parts_i_R3_H3_R1.H2` (the superlinear connected bipartite
Turán limit core of `$500` Erdős Problem 713 Part I) by unconditionally eliminating all trees:

1. **Greedy Tree-Embedding Bound, Non-Acyclicity, & `4 ≤ q` (`H1`)**:
   - **(Linear Extremal Bound for Trees)**: every connected acyclic graph (tree) `G : SimpleGraph (Fin q)`
     satisfies `∀ n : ℕ, extremalNumber n G ≤ q * n` (proved via minimum-degree core pruning and
     leaf-by-leaf greedy embedding);
   - **(Superlinear Non-Acyclicity & Even-Cycle Order Lower Bound)**: consequently, any connected
     bipartite graph `G : SimpleGraph (Fin q)` with `Tendsto (fun n => (extremalNumber n G : ℝ) / n) atTop atTop`
     must satisfy `¬ G.IsAcyclic` and `4 ≤ q` (since a bipartite cycle has even length `≥ 4`).
2. **Cyclic Bipartite (`4 ≤ q`) Superlinear Core (`H2`)**: restricts the superlinear Turán limit
   core strictly to non-acyclic connected bipartite graphs on `Fin q` with `4 ≤ q`.
-/

namespace OMA.R_Erdos713_erdos_713_parts_i_R3_H3_R1_H2_R1

open Filter SimpleGraph
open scoped Topology Classical

/-- Linear extremal bound for trees (`extremalNumber n G ≤ q * n`), forcing `¬ G.IsAcyclic` and
`4 ≤ q` for every superlinear connected bipartite graph `G : SimpleGraph (Fin q)`. -/
def H1 : Prop :=
  (∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.Connected → G.IsAcyclic →
    ∀ n : ℕ, extremalNumber n G ≤ q * n) ∧
  (∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → G.Connected →
    Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / n) atTop atTop →
    ¬ G.IsAcyclic ∧ 4 ≤ q)

/-- Superlinear Turán limit core restricted to cyclic connected bipartite graphs with `4 ≤ q`. -/
def H2 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), 4 ≤ q → G.IsBipartite → G.Connected → ¬ G.IsAcyclic →
    Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / n) atTop atTop →
    ∃ a c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / (n : ℝ) ^ a) atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R3_H3_R1.H2 := by
  rintro ⟨_, hcyc⟩ h2 q G hbip hconn hsup
  obtain ⟨hna, hq4⟩ := hcyc q G hbip hconn hsup
  exact h2 q G hq4 hbip hconn hna hsup

end OMA.R_Erdos713_erdos_713_parts_i_R3_H3_R1_H2_R1
