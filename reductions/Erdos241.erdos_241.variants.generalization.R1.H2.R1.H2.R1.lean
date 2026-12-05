import OMAReductions.R_Erdos241_erdos_241_variants_generalization_R1_H2_R1

open Filter Asymptotics Finset

namespace OMA.R_Erdos241_erdos_241_variants_generalization_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (g h : ℕ → ℝ), (∀ N, 0 ≤ h N) →
    (∀ k : ℕ, ∀ᶠ N in atTop, g N ≤ (1 + (1 : ℝ) / ((k : ℝ) + 1)) * h N) →
    ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ N in atTop, g N ≤ (1 + ε N) * h N

def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∀ k : ℕ,
    ∀ᶠ N in atTop, (Erdos241.f N r : ℝ) ≤ (1 + (1 : ℝ) / ((k : ℝ) + 1)) * (N : ℝ) ^ ((1 : ℝ) / r)

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_variants_generalization_R1_H2_R1.H2 := by
  intro h1 h2
  intro r hr
  exact h1 (fun N => (Erdos241.f N r : ℝ)) (fun N => (N : ℝ) ^ ((1 : ℝ) / r))
    (fun N => Real.rpow_nonneg (Nat.cast_nonneg N) _) (h2 r hr)

end OMA.R_Erdos241_erdos_241_variants_generalization_R1_H2_R1_H2_R1
