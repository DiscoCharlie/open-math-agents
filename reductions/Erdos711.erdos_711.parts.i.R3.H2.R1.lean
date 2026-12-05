import OMAReductions.R_Erdos711_erdos_711_parts_i_R3
import Mathlib

/-!
# Dyadic-Precision Power-Lifting Reduction (`Erdos711.parts.i.R3.H2.R1`)

We deepen `OMA.R_Erdos711_erdos_711_parts_i_R3.H2` (the integer exponent core
`∀ j ≥ 1, ∃ N, ∀ n ≥ N, ∀ m, ∃ L, HasDivisibleDistinctTuple n m L ∧ L ^ j ≤ n ^ (j + 1)`)
by proving exact `j₁ ≤ j₂` power-lifting monotonicity, restricting the precision parameter
strictly to powers of two `j = 2 ^ k`:

1. **Power-Lifting Exponent Monotonicity (`H1`)**: for any `1 ≤ j₁ ≤ j₂` and `1 ≤ n`,
   `L ^ j₂ ≤ n ^ (j₂ + 1)` implies `L ^ j₁ ≤ n ^ (j₁ + 1)`.
2. **Dyadic-Precision Core (`H2`)**: restricts `j` to `2 ^ k` (`k : ℕ`).
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1

/-- Exact `j₁ ≤ j₂` power-lifting monotonicity: `L ^ j₂ ≤ n ^ (j₂ + 1) → L ^ j₁ ≤ n ^ (j₁ + 1)`. -/
def H1 : Prop :=
  ∀ j₁ j₂ L n : ℕ, 1 ≤ j₁ → j₁ ≤ j₂ → 1 ≤ n → L ^ j₂ ≤ n ^ (j₂ + 1) → L ^ j₁ ≤ n ^ (j₁ + 1)

/-- Dyadic-precision (`j = 2 ^ k`) core for Erdős Problem 711 Part I. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ m, ∃ L,
    Erdos711.HasDivisibleDistinctTuple n m L ∧ L ^ (2 ^ k) ≤ n ^ (2 ^ k + 1)

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R3.H2 := by
  intro hlift h2 j hj
  obtain ⟨N, hN⟩ := h2 j
  refine ⟨max N 1, fun n hn m => ?_⟩
  have hN' : N ≤ n := (le_max_left N 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  obtain ⟨L, htup, hL⟩ := hN n hN' m
  exact ⟨L, htup, hlift j (2 ^ j) L n hj Nat.lt_two_pow_self.le hn1 hL⟩

end OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1
