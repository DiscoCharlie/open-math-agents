import OMAReductions.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Filter SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite →
    (∀ v, 2 ≤ G.degree v) →
    (∀ R : Finset (Fin q), (∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R)) →
      ∃ v ∉ R, 4 ≤ G.degree v) →
    8 ≤ q ∧ q + 2 ≤ G.edgeFinset.card

def H2 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), 8 ≤ q → q + 2 ≤ G.edgeFinset.card →
    G.Connected → G.IsBipartite →
    (∀ v, 2 ≤ G.degree v) →
    (∀ R : Finset (Fin q), (∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R)) →
      ∃ v ∉ R, 4 ≤ G.degree v) →
    ∀ α : ℝ, α ∈ Set.Ioo (5 / 3 : ℝ) 2 →
      (fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n G : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 q G hconn hbip hdeg2 hdeg4 α hα hO hnoo
  rcases h1 q G hbip hdeg2 hdeg4 with ⟨hq8, hedge⟩
  exact h2 q G hq8 hedge hconn hbip hdeg2 hdeg4 α hα hO hnoo

end OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1
