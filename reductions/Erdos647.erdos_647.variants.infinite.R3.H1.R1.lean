import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R3

namespace OMA.R_Erdos647_erdos_647_variants_infinite_R3_H1_R1

def H1 : Prop :=
  (∀ k : ℕ, 3 ≤ k → ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧
    ∀ j : ℕ, 0 < j → j < k → ∃ p : ℕ, p.Prime ∧ n = j * (p + 1)) →
  ∀ k : ℕ, {n : ℕ | ∀ j : ℕ, 0 < j → j < k → ∃ p : ℕ, p.Prime ∧ n - j = j * p}.Infinite

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧
    ∀ j : ℕ, 0 < j → j < k → ∃ p : ℕ, p.Prime ∧ n = j * (p + 1)

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_variants_infinite_R3.H1 := fun h1 h2 => h1 h2

end OMA.R_Erdos647_erdos_647_variants_infinite_R3_H1_R1
