import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H3_R1

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H3_R1_H3_R1

open Filter Topology Asymptotics SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (f : ℕ → ℝ) (a c : ℝ), 0 < c →
    Tendsto (fun n : ℕ => f n / (n : ℝ) ^ a) atTop (𝓝 c) →
    IsEquivalent atTop f (fun n : ℕ => c * (n : ℝ) ^ a)

def H2 : Prop :=
  ∀ (r : ℕ) (J : SimpleGraph (Fin r)), J.IsBipartite → J.Connected →
    (∀ v, 2 ≤ J.degree v) → (∃ v, 3 ≤ J.degree v) → 12 ≤ r → 13 ≤ J.edgeFinset.card →
    r < J.edgeFinset.card →
    (¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J) → (¬ cycleGraph 6 ⊑ J) →
    Tendsto (fun n : ℕ => (extremalNumber n J : ℝ) / n) atTop atTop →
    ∃ a c : ℝ, a ∈ Set.Ioo (1 : ℝ) 2 ∧ 0 < c ∧
      Tendsto (fun n : ℕ => (extremalNumber n J : ℝ) / (n : ℝ) ^ a) atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 r J hbip hconn hdeg hbranch hr hedge hno4 hno6 hsup
  obtain ⟨a, c, ha, hc, htend⟩ := h2 r J hbip hconn hdeg hbranch hr (by omega) hedge hno4 hno6 hsup
  exact ⟨a, c, ha, hc, h1 _ a c hc htend⟩

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H3_R1_H3_R1
