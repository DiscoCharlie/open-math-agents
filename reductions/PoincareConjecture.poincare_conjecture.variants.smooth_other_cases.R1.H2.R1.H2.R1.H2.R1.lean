import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H2_R1
import Mathlib

/-!
# Exact 14-Dimension `mod 4` Partition of Even Dimensions `170 < n ≤ 200`, `n ≠ 176` (`smooth_other_cases.R1.H2.R1.H2.R1.H2.R1`)

We deepen `OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H2_R1.H2`
by partitioning the exact `14` remaining even dimensions in `(170, 200] \ {176}` into two
disjoint `7`-element sets by residue modulo `4`:

1. **Exact 14-Element `mod 4` Partition (`H1`)**: an integer `n` satisfies
   `170 < n ∧ n ≤ 200 ∧ n % 2 = 0 ∧ n ≠ 176` if and only if
   `n ∈ ({174, 178, 182, 186, 190, 194, 198} : Set ℕ)` (`n ≡ 2 (mod 4)`, Kervaire-type) or
   `n ∈ ({172, 180, 184, 188, 192, 196, 200} : Set ℕ)` (`n ≡ 0 (mod 4)`).
2. **Seven Kervaire-Type Dimensions (`H2`)**: `∀ n ∈ {174, 178, 182, 186, 190, 194, 198}, ¬ SmoothConjectureFor.{0} n`.
3. **Seven Divisible-by-4 Dimensions (`H3`)**: `∀ n ∈ {172, 180, 184, 188, 192, 196, 200}, ¬ SmoothConjectureFor.{0} n`.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H2_R1_H2_R1

open PoincareConjecture

/-- Exact `mod 4` partition of `{n | 170 < n ∧ n ≤ 200 ∧ n % 2 = 0 ∧ n ≠ 176}` into two
7-element sets. -/
def H1 : Prop :=
  ∀ n : ℕ, (170 < n ∧ n ≤ 200 ∧ n % 2 = 0 ∧ n ≠ 176) ↔
    (n ∈ ({174, 178, 182, 186, 190, 194, 198} : Set ℕ) ∨
     n ∈ ({172, 180, 184, 188, 192, 196, 200} : Set ℕ))

/-- The seven `n ≡ 2 (mod 4)` Kervaire-type dimensions in `(170, 200]`. -/
def H2 : Prop :=
  ∀ n : ℕ, n ∈ ({174, 178, 182, 186, 190, 194, 198} : Set ℕ) → ¬ SmoothConjectureFor.{0} n

/-- The seven `n ≡ 0 (mod 4)` dimensions in `(170, 200] \ {176}`. -/
def H3 : Prop :=
  ∀ n : ℕ, n ∈ ({172, 180, 184, 188, 192, 196, 200} : Set ℕ) → ¬ SmoothConjectureFor.{0} n

theorem main : H1 → H2 → H3 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H2_R1.H2 := by
  intro hpart h2 h3 n h170 h200 heven h176
  rcases (hpart n).mp ⟨h170, h200, heven, h176⟩ with hkerv | hdiv4
  · exact h2 n hkerv
  · exact h3 n hdiv4

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H2_R1_H2_R1
