import OMAReductions.R_Erdos13_erdos_13_variants_general_R3_H2_R1

namespace OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  (∀ r : ℕ, 3 ≤ r → ∃ C : ℕ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ (b : Fin r → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) →
    (r + 1) * A.card ≤ N + C) →
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ (b : Fin r → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) →
    (A.card : ℝ) ≤ (N : ℝ) / (r + 1) + C

def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℕ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ (b : Fin r → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) →
    (r + 1) * A.card ≤ N + C

theorem main : H1 → H2 → OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1_H2_R1
