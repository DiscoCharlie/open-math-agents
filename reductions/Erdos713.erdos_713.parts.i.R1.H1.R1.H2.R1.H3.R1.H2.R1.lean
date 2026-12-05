import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H3_R1

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H3_R1_H2_R1

open Filter Topology Asymptotics SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (f : ℕ → ℝ) (c : ℝ), 0 < c →
    Tendsto (fun n : ℕ => f n / (n : ℝ) ^ (5 / 4 : ℝ)) atTop (𝓝 c) →
    IsEquivalent atTop f (fun n : ℕ => c * (n : ℝ) ^ (5 / 4 : ℝ))

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n : ℕ => (extremalNumber n (fromRel
      (fun x y : Fin 5 ⊕ (turanGraph 5 2).edgeSet =>
        ∃ p e, x = Sum.inl p ∧ y = Sum.inr e ∧ p ∈ e.val)) : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ))
      atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2
  rcases h2 with ⟨c, hc, htend⟩
  exact ⟨c, hc, h1 _ c hc htend⟩

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H3_R1_H2_R1
