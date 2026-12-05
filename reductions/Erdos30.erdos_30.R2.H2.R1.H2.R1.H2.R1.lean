import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H2_R1

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∀ r : ℕ, ∃ M : ℕ, 1 ≤ M ∧ ∀ N : ℕ, M ≤ N →
    (Erdos30.h N : ℝ) ≤ Real.sqrt (N : ℝ) + (N : ℝ) ^ ((1 : ℝ) / 2 ^ (r + 3))) →
  ∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / 4 → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    (Erdos30.h N : ℝ) ≤ Real.sqrt (N : ℝ) + (N : ℝ) ^ δ

def H2 : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, 1 ≤ M ∧ ∀ N : ℕ, M ≤ N →
    (Erdos30.h N : ℝ) ≤ Real.sqrt (N : ℝ) + (N : ℝ) ^ ((1 : ℝ) / 2 ^ (r + 3))

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R1_H2_R1
