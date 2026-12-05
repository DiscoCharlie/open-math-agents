import OMAReductions.R_Erdos120_erdos_120_R1_H2_R1

open Filter Topology Erdos120

namespace OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a : ℕ → ℝ, StrictAnti a → (∀ n, 0 < a n) →
    ¬ Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 1) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, a (n + 1) ≤ (1 - δ) * a n

def H2 : Prop :=
  ∀ a : ℕ → ℝ, StrictAnti a → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, a (n + 1) ≤ (1 - δ) * a n) →
    ∃ B : Set ℝ, B ⊆ Set.range a ∧ Erdos120For B

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R1_H2_R1.H1 := by
  intro h1 h2 a hanti hpos htend hnt
  exact h2 a hanti hpos htend (h1 a hanti hpos hnt)

end OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1
