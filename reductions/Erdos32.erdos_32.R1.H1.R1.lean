import OMAReductions.R_Erdos32_erdos_32_R1

open Filter Finset Asymptotics
open scoped Classical

namespace OMA.R_Erdos32_erdos_32_R1_H1_R1

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ k ≤ ε

def H2 : Prop :=
  ∀ k : ℕ, ∀ᶠ j : ℕ in atTop,
    ∃ B : Finset ℕ,
      (∀ a ∈ B, 2 ^ (2 ^ j) ≤ a) ∧
      (B.card : ℝ) ≤ ((1 : ℝ) / (2 : ℝ) ^ k) * ((2 ^ j : ℕ) : ℝ) ^ 2 ∧
      (((Finset.Ico (2 ^ (2 ^ (j + 1))) (2 ^ (2 ^ (j + 2)))).filter
        (fun n => Even n ∧ ¬ ∃ p, p.Prime ∧ ∃ a ∈ B, n = p + a)).card : ℝ) ≤
        ((1 : ℝ) / (2 : ℝ) ^ k) * ((2 ^ j : ℕ) : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos32_erdos_32_R1.H1 := by
  intro h1 h2 ε hε
  rcases h1 ε hε with ⟨k, hk⟩
  filter_upwards [h2 k] with j hj
  rcases hj with ⟨B, hBlo, hBcard, hmiss⟩
  have hsq : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ^ 2 := by positivity
  refine ⟨B, hBlo, le_trans hBcard (mul_le_mul_of_nonneg_right hk hsq),
    le_trans hmiss (mul_le_mul_of_nonneg_right hk hsq)⟩

end OMA.R_Erdos32_erdos_32_R1_H1_R1
