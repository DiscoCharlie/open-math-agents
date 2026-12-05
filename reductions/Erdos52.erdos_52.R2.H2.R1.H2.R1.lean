import OMAReductions.R_Erdos52_erdos_52_R2_H2_R1

namespace OMA.R_Erdos52_erdos_52_R2_H2_R1_H2_R1

open scoped Pointwise

def H1 : Prop :=
  (∀ j : ℕ, ∃ K M : ℕ, 2 ≤ M ∧ ∀ A : Finset ℤ, 3 ≤ A.card → M < A.card →
    2 * A.card - 1 ≤ (A + A).card →
    (M * max (A + A).card (A * A).card) ^ (2 ^ (j + 2)) < A.card ^ (2 * 2 ^ (j + 2) - 2) →
    ∃ (I : Finset ℤ) (a d : ℤ), d ≠ 0 ∧
      (∀ i ∈ I, 0 ≤ i ∧ i ≤ (A.card ^ K : ℕ) ∧ a + d * i ∈ A ∧ a + d * i ≠ 0) ∧
      A.card ^ (2 * 2 ^ (j + 2) - 1) ≤ (I.card ^ 2) ^ (2 ^ (j + 2))) →
  ∀ k : ℕ, 3 ≤ k → ∃ K M : ℕ, 1 ≤ M ∧ ∀ A : Finset ℤ, 2 ≤ A.card →
    (M * max (A + A).card (A * A).card) ^ k < A.card ^ (2 * k - 2) →
    ∃ (I : Finset ℤ) (a d : ℤ), d ≠ 0 ∧
      (∀ i ∈ I, 0 ≤ i ∧ i ≤ (A.card ^ K : ℕ) ∧ a + d * i ∈ A ∧ a + d * i ≠ 0) ∧
      A.card ^ (2 * k - 1) ≤ (I.card ^ 2) ^ k

def H2 : Prop :=
  ∀ j : ℕ, ∃ K M : ℕ, 2 ≤ M ∧ ∀ A : Finset ℤ, 3 ≤ A.card → M < A.card →
    2 * A.card - 1 ≤ (A + A).card →
    (M * max (A + A).card (A * A).card) ^ (2 ^ (j + 2)) < A.card ^ (2 * 2 ^ (j + 2) - 2) →
    ∃ (I : Finset ℤ) (a d : ℤ), d ≠ 0 ∧
      (∀ i ∈ I, 0 ≤ i ∧ i ≤ (A.card ^ K : ℕ) ∧ a + d * i ∈ A ∧ a + d * i ≠ 0) ∧
      A.card ^ (2 * 2 ^ (j + 2) - 1) ≤ (I.card ^ 2) ^ (2 ^ (j + 2))

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R2_H2_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos52_erdos_52_R2_H2_R1_H2_R1
