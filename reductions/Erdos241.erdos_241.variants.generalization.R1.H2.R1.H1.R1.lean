import OMAReductions.R_Erdos241_erdos_241_variants_generalization_R1_H2_R1

open Filter Asymptotics

namespace OMA.R_Erdos241_erdos_241_variants_generalization_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (g : ℕ → ℝ),
    (∀ k : ℕ, ∀ᶠ N : ℕ in atTop, g N ≤ (1 + 1 / ((k : ℝ) + 1)) * (N : ℝ) ^ ((1 : ℝ) / 3)) →
    ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ N : ℕ in atTop, g N ≤ (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3)

def H2 : Prop :=
  ∀ k : ℕ, ∀ᶠ N : ℕ in atTop,
    (Erdos241.f N 3 : ℝ) ≤ (1 + 1 / ((k : ℝ) + 1)) * (N : ℝ) ^ ((1 : ℝ) / 3)

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_variants_generalization_R1_H2_R1.H1 := by
  intro h1 h2
  exact h1 (fun N => (Erdos241.f N 3 : ℝ)) h2

end OMA.R_Erdos241_erdos_241_variants_generalization_R1_H2_R1_H1_R1
