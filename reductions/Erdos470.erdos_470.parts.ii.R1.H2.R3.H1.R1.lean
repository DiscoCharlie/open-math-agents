import OMAReductions.R_Erdos470_erdos_470_parts_ii_R1_H2_R3

namespace OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R3_H1_R1

def H1 : Prop :=
  (∃ M : ℕ, 3 ≤ M ∧ ∀ p g : ℕ, p.Prime → (p + 2 * g).Prime → M ≤ p → 2 ≤ g →
    (∀ r : ℕ, p < r → r < p + 2 * g → ¬ r.Prime) → 24 * g * (g - 1) ≤ p) →
  ∃ M : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → M ≤ p → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) → 6 * (q - p) * (q - p - 2) ≤ p

def H2 : Prop :=
  ∃ M : ℕ, 3 ≤ M ∧ ∀ p g : ℕ, p.Prime → (p + 2 * g).Prime → M ≤ p → 2 ≤ g →
    (∀ r : ℕ, p < r → r < p + 2 * g → ¬ r.Prime) → 24 * g * (g - 1) ≤ p

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R3.H1 := fun h1 h2 => h1 h2

end OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R3_H1_R1
