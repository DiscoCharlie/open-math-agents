import OMAReductions.R_Erdos52_erdos_52_R3_H1_R1_H2_R1

namespace OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1_H2_R1

open Finset
open scoped Pointwise

def H1 : Prop :=
  (∀ j : ℕ, ∃ D : ℕ, 1 ≤ D ∧ ∀ A : Finset ℕ, 3 ≤ A.card →
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    2 * A.card - 1 ≤ (A + A).card →
    (A + A).card ^ 2 ≤ A.card ^ 3 →
    A.card ^ 5 ≤ addEnergy A A ^ 2 →
    A.card ^ (2 * 2 ^ (j + 2) - 1) ≤ (D * (A * A).card) ^ (2 ^ (j + 2))) →
  ∀ m : ℕ, 3 ≤ m → ∃ D : ℕ, 1 ≤ D ∧ ∀ A : Finset ℕ,
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    (A + A).card ^ 2 ≤ A.card ^ 3 →
    A.card ^ 5 ≤ addEnergy A A ^ 2 →
    A.card ^ (2 * m - 1) ≤ (D * (A * A).card) ^ m

def H2 : Prop :=
  ∀ j : ℕ, ∃ D : ℕ, 1 ≤ D ∧ ∀ A : Finset ℕ, 3 ≤ A.card →
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    2 * A.card - 1 ≤ (A + A).card →
    (A + A).card ^ 2 ≤ A.card ^ 3 →
    A.card ^ 5 ≤ addEnergy A A ^ 2 →
    A.card ^ (2 * 2 ^ (j + 2) - 1) ≤ (D * (A * A).card) ^ (2 ^ (j + 2))

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1_H2_R1
