import OMAReductions.R_Erdos66_erdos_66_R1

/-!
# Erdős Problem 66 (`R1.H2`): integer discrepancy `D : ℕ`, non-negative `e`, and `2 ≤ n ≤ N` core

The parent subgoal asks for `a > 0`, `D ≥ 0`, and `e → 0` such that at every finite horizon `N`,
some `S ⊆ range (N + 1)` achieves prefix discrepancy `≤ D` and normalized centered convolution
`|sumConv d d n / Real.log n| ≤ e n` for all `n ≤ N`.

We make three exact simplifications:
1. Normalize `D : ℝ` (`0 ≤ D`) to a natural number `D : ℕ`.
2. Normalize the vanishing envelope `e : ℕ → ℝ` to be non-negative (`∀ n, 0 ≤ e n`).
3. Discharge `n = 0` and `n = 1` unconditionally (since `Real.log 0 = Real.log 1 = 0`, making
   `|sumConv d d n / Real.log n| = 0 ≤ e n`), restricting the convolution bound to `2 ≤ n ≤ N`.
-/

namespace OMA.R_Erdos66_erdos_66_R1_H2_R1

open AdditiveCombinatorics Filter Finset Topology

/-- Bridge: integer-discrepancy, non-negative-envelope, `2 ≤ n ≤ N` rounding implies `R1.H2`. -/
def H1 : Prop :=
  (∃ a : ℝ, 0 < a ∧
      let p : ℕ → ℝ := fun i ↦ a * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1))
      ∃ D : ℕ, ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
        ∀ N : ℕ, ∃ S : Finset ℕ, S ⊆ range (N + 1) ∧
          let d : ℕ → ℝ := fun i ↦ (if i ∈ S then 1 else 0) - p i
          (∀ n ≤ N, |∑ i ∈ range (n + 1), d i| ≤ (D : ℝ)) ∧
          (∀ n ≤ N, 2 ≤ n → |sumConv d d n / Real.log n| ≤ e n)) →
    ∃ a : ℝ, 0 < a ∧
      let p : ℕ → ℝ := fun i ↦ a * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1))
      ∃ D : ℝ, 0 ≤ D ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ N : ℕ, ∃ S : Finset ℕ, S ⊆ range (N + 1) ∧
          let d : ℕ → ℝ := fun i ↦ (if i ∈ S then 1 else 0) - p i
          ∀ n ≤ N, |∑ i ∈ range (n + 1), d i| ≤ D ∧
            |sumConv d d n / Real.log n| ≤ e n

/-- Finite-horizon rounding core with `D : ℕ`, `0 ≤ e n`, and convolution bound for `2 ≤ n ≤ N`. -/
def H2 : Prop :=
  ∃ a : ℝ, 0 < a ∧
    let p : ℕ → ℝ := fun i ↦ a * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1))
    ∃ D : ℕ, ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ N : ℕ, ∃ S : Finset ℕ, S ⊆ range (N + 1) ∧
        let d : ℕ → ℝ := fun i ↦ (if i ∈ S then 1 else 0) - p i
        (∀ n ≤ N, |∑ i ∈ range (n + 1), d i| ≤ (D : ℝ)) ∧
        (∀ n ≤ N, 2 ≤ n → |sumConv d d n / Real.log n| ≤ e n)

theorem main : H1 → H2 → OMA.R_Erdos66_erdos_66_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos66_erdos_66_R1_H2_R1
