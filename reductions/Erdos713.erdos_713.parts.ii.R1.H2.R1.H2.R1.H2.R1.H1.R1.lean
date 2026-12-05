import OMAReductions.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Filter SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite →
    (∀ v, 2 ≤ G.degree v) →
    (∀ R : Finset (Fin q), (∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R)) →
      ∃ v ∉ R, 3 ≤ G.degree v) →
    6 ≤ q ∧ q + 1 ≤ G.edgeFinset.card

def H2 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), 6 ≤ q → q + 1 ≤ G.edgeFinset.card →
    G.Connected → G.IsBipartite →
    (∀ v, 2 ≤ G.degree v) →
    (∀ R : Finset (Fin q), (∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R)) →
      ∃ v ∉ R, 3 ≤ G.degree v) →
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free G →
    ∀ α : ℝ, α ∈ Set.Ioo (3 / 2 : ℝ) (5 / 3 : ℝ) →
      (fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n G : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 q G hconn hbip hdeg2 hdeg3 hk33 α hα hO hnoo
  rcases h1 q G hbip hdeg2 hdeg3 with ⟨hq6, hedge⟩
  exact h2 q G hq6 hedge hconn hbip hdeg2 hdeg3 hk33 α hα hO hnoo

end OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R1_H1_R1
