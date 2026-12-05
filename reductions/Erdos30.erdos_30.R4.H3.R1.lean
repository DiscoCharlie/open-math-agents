import OMAReductions.R_Erdos30_erdos_30_R4

/-!
# Erdős Problem 30 (`R4.H3`): pure-`ℕ` dyadic Sidon excess core at stride-6 squares

The parent subgoal asks that for every `0 < δ < 1 / 2`, eventually
`(Erdos30.h ((6 * s) ^ 2) : ℝ) ≤ 6 * s + (6 * s) ^ δ`.

We eliminate `ℝ`, real `rpow`, and arbitrary `δ ∈ (0, 1 / 2)` completely:
monotone reduction to dyadic exponents `δ = 1 / 2 ^ (m + 1)` and exact `2 ^ (m + 1)`-th powering
yield the pure-`ℕ` core `(Erdos30.h ((6 * s) ^ 2) - 6 * s) ^ (2 ^ (m + 1)) ≤ 6 * s`.
-/

namespace OMA.R_Erdos30_erdos_30_R4_H3_R1

/-- Bridge: pure-`ℕ` dyadic excess bounds at stride-6 squares imply the parent real `rpow` core. -/
def H1 : Prop :=
  (∀ m : ℕ, ∃ K : ℕ, ∀ s : ℕ, K ≤ s →
      (Erdos30.h ((6 * s) ^ 2) - 6 * s) ^ (2 ^ (m + 1)) ≤ 6 * s) →
    ∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / 2 → ∃ K : ℕ, ∀ s : ℕ, K ≤ s →
      (Erdos30.h ((6 * s) ^ 2) : ℝ) ≤ 6 * (s : ℝ) + (6 * (s : ℝ)) ^ δ

/-- Pure-`ℕ` dyadic excess core at stride-6 squares `(6 * s) ^ 2`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ K : ℕ, ∀ s : ℕ, K ≤ s →
    (Erdos30.h ((6 * s) ^ 2) - 6 * s) ^ (2 ^ (m + 1)) ≤ 6 * s

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R4.H3 := fun h1 h2 => h1 h2

end OMA.R_Erdos30_erdos_30_R4_H3_R1
