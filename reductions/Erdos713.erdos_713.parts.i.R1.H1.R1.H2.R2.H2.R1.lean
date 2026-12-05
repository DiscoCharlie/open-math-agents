import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R2

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R2_H2_R1

open Filter Topology SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (r : ℕ) (J : SimpleGraph (Fin r)), J.IsBipartite → J.Connected → (∀ v, 2 ≤ J.degree v) →
    ¬ Nonempty (J ≃g completeBipartiteGraph (Fin 2) (Fin 2)) →
    5 ≤ r ∧ r ≤ J.edgeFinset.card

def H2 : Prop :=
  ∀ (r : ℕ) (J : SimpleGraph (Fin r)), 5 ≤ r → r ≤ J.edgeFinset.card →
    J.IsBipartite → J.Connected → (∀ v, 2 ≤ J.degree v) →
    ¬ Nonempty (J ≃g completeBipartiteGraph (Fin 2) (Fin 2)) →
    Tendsto (fun n : ℕ => (extremalNumber n J : ℝ) / n) atTop atTop →
    ∀ α ∈ Set.Ioo (1 : ℝ) 2,
      Tendsto (fun k : ℕ => Real.log (extremalNumber (k ^ 2) J : ℝ) / (2 * Real.log k)) atTop (𝓝 α) →
      ∃ c : ℝ, 0 < c ∧ Tendsto
        (fun k : ℕ => ((extremalNumber (k ^ 2) J : ℝ) / ((k ^ 2).choose 2 : ℝ)) * (k : ℝ) ^ (2 * (2 - α))) atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 r J hbip hconn hdeg hnoK22 hsup α hα hslope
  rcases h1 r J hbip hconn hdeg hnoK22 with ⟨hr5, hedge⟩
  exact h2 r J hr5 hedge hbip hconn hdeg hnoK22 hsup α hα hslope

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R2_H2_R1
