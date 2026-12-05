import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H3_R1

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H3_R1_H1_R1

open Filter Topology Asymptotics SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (f : ℕ → ℝ) (a c : ℝ), 0 < c →
    Tendsto (fun n : ℕ => f n / (n : ℝ) ^ a) atTop (𝓝 c) →
    IsEquivalent atTop f (fun n : ℕ => c * (n : ℝ) ^ a)

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    ∃ a c : ℝ, a ∈ Set.Ioo (1 : ℝ) 2 ∧ 0 < c ∧
      Tendsto (fun n : ℕ => (extremalNumber n (cycleGraph (2 * k)) : ℝ) / (n : ℝ) ^ a)
        atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 m hm heven
  rcases heven with ⟨k, rfl⟩
  have hk : 4 ≤ k := by omega
  obtain ⟨a, c, ha, hc, htend⟩ := h2 k hk
  have h2k : k + k = 2 * k := by omega
  rw [h2k]
  exact ⟨a, c, ha, hc, h1 _ a c hc htend⟩

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H3_R1_H1_R1
