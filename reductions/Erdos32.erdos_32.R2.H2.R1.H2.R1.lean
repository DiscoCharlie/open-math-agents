import OMAReductions.R_Erdos32_erdos_32_R2_H2_R1

namespace OMA.R_Erdos32_erdos_32_R2_H2_R1_H2_R1

def H1 : Prop :=
  (∃ B : ℕ → Finset ℕ,
    (∀ k : ℕ, ∀ a ∈ B k, 2 ^ k ≤ a ∧ a < 2 ^ (k + 1)) ∧
    (∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → ∀ n : ℕ, 2 ^ k ≤ n → n < 2 ^ (k + 1) → ¬ n.Prime →
      ∃ p : ℕ, p.Prime ∧ ∃ j ≤ k, ∃ a ∈ B j, n = p + a) ∧
    (∀ r : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      2 ^ r * (∑ j ∈ Finset.range (k + 1), (B j).card) ≤ k ^ 2)) →
  ∃ B : ℕ → Finset ℕ,
    (∀ k : ℕ, ∀ a ∈ B k, 2 ^ k ≤ a ∧ a < 2 ^ (k + 1)) ∧
    (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ n : ℕ, 2 ^ k ≤ n → n < 2 ^ (k + 1) → ¬ n.Prime →
      ∃ p : ℕ, p.Prime ∧ ∃ j ≤ k, ∃ a ∈ B j, n = p + a) ∧
    (∀ M : ℕ, 1 ≤ M → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      M * (∑ j ∈ Finset.range (k + 1), (B j).card) ≤ k ^ 2)

def H2 : Prop :=
  ∃ B : ℕ → Finset ℕ,
    (∀ k : ℕ, ∀ a ∈ B k, 2 ^ k ≤ a ∧ a < 2 ^ (k + 1)) ∧
    (∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → ∀ n : ℕ, 2 ^ k ≤ n → n < 2 ^ (k + 1) → ¬ n.Prime →
      ∃ p : ℕ, p.Prime ∧ ∃ j ≤ k, ∃ a ∈ B j, n = p + a) ∧
    (∀ r : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      2 ^ r * (∑ j ∈ Finset.range (k + 1), (B j).card) ≤ k ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos32_erdos_32_R2_H2_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos32_erdos_32_R2_H2_R1_H2_R1
