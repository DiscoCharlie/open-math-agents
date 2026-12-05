import OMAReductions.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Filter SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.Connected → G.IsBipartite →
    (∀ v, 2 ≤ G.degree v) → (completeBipartiteGraph (Fin 2) (Fin 2)).Free G →
    (cycleGraph 6).Free G →
    8 ≤ q ∧ q ≤ G.edgeFinset.card

def H2 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), 8 ≤ q → q ≤ G.edgeFinset.card →
    G.Connected → G.IsBipartite →
    (∀ v, 2 ≤ G.degree v) → (completeBipartiteGraph (Fin 2) (Fin 2)).Free G →
    (cycleGraph 6).Free G →
    ∀ α : ℝ, α ∈ Set.Ioo 1 (4 / 3 : ℝ) →
      (fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n G : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 q G hconn hbip hdeg hc4 hc6 α hα hO hnoo
  rcases h1 q G hconn hbip hdeg hc4 hc6 with ⟨hq8, hedge⟩
  exact h2 q G hq8 hedge hconn hbip hdeg hc4 hc6 α hα hO hnoo

end OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H1_R1_H1_R1
