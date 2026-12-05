import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H2_R1

open PoincareConjecture

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 170 < n → n ≤ 200 → n % 2 = 0 → n ≠ 176 →
    n ∈ ({172, 180, 184, 188, 192, 196, 200} : Set ℕ) ∨
    n ∈ ({174, 178, 182, 186, 190, 194, 198} : Set ℕ)

def H2 : Prop :=
  ∀ n : ℕ, n ∈ ({172, 180, 184, 188, 192, 196, 200} : Set ℕ) → ¬ SmoothConjectureFor.{0} n

def H3 : Prop :=
  ∀ n : ℕ, n ∈ ({174, 178, 182, 186, 190, 194, 198} : Set ℕ) → ¬ SmoothConjectureFor.{0} n

theorem main : H1 → H2 → H3 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  intro n h170 h200 hev h176
  rcases h1 n h170 h200 hev h176 with h4k | h4k2
  · exact h2 n h4k
  · exact h3 n h4k2

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H2_R1_H2_R1
