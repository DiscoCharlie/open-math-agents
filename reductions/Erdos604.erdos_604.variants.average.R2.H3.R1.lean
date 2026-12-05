import OMAReductions.R_Erdos604_erdos_604_variants_average_R2

/-!
# Erdős Problem 604 (average, `R2.H3`): integer base-3 log squared pinned-distance core

The parent subgoal asks for `c > 0` such that eventually every `n`-point planar configuration `A`
with small collinear and bisector-sparse subsets and many isosceles triangles at every apex has
some pin `x ∈ A` with `c * n / √(log n) ≤ distinctDistancesFrom A x`.

Since `3 ^ (Nat.log 3 n) ≤ n` and `1 < Real.log 3` (as `e < 3`), we have
`(Nat.log 3 n : ℝ) ≤ Real.log n` for all `n ≥ 3`. Setting `c = 1 / K` for a positive integer
`K ≥ 1` and squaring both sides eliminates `c : ℝ`, `Real.sqrt`, `Real.log`, division, and
`Filter.Eventually` from the conclusion, reducing to the pure-`ℕ` inequality
`n ^ 2 ≤ K ^ 2 * Nat.log 3 n * (distinctDistancesFrom A x) ^ 2`.
-/

namespace OMA.R_Erdos604_erdos_604_variants_average_R2_H3_R1

open Filter Finset EuclideanGeometry

/-- Bridge: pure-`ℕ` squared base-3 log pinned-distance bounds imply the parent `c * n / √log n` core. -/
def H1 : Prop :=
  (∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n → 3 ≤ n → ∀ A : Finset ℝ², #A = n →
      (∀ B ⊆ A, Collinear ℝ (B : Set ℝ²) → (#B : ℝ) * Real.log n < n) →
      (∀ B ⊆ A, (∀ y ∈ A, ∀ z ∈ A, y ≠ z →
        #(B.filter fun x => dist x y = dist x z) ≤ 2) → (#B : ℝ) * Real.log n < n) →
      (∀ x ∈ A, ((n : ℝ) - 1) * Real.sqrt (Real.log n) <
        (#(A.offDiag.filter fun p => dist x p.1 = dist x p.2) : ℝ)) →
      ∃ x ∈ A, n ^ 2 ≤ K ^ 2 * Nat.log 3 n * (distinctDistancesFrom A x) ^ 2) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n →
      (∀ B ⊆ A, Collinear ℝ (B : Set ℝ²) → (#B : ℝ) * Real.log n < n) →
      (∀ B ⊆ A, (∀ y ∈ A, ∀ z ∈ A, y ≠ z →
        #(B.filter fun x => dist x y = dist x z) ≤ 2) → (#B : ℝ) * Real.log n < n) →
      (∀ x ∈ A, ((n : ℝ) - 1) * Real.sqrt (Real.log n) <
        (#(A.offDiag.filter fun p => dist x p.1 = dist x p.2) : ℝ)) →
      ∃ x ∈ A, c * (n : ℝ) / Real.sqrt (Real.log n) ≤ (distinctDistancesFrom A x : ℝ)

/-- Integer base-3 log squared pinned-distance core with explicit threshold `N`. -/
def H2 : Prop :=
  ∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n → 3 ≤ n → ∀ A : Finset ℝ², #A = n →
    (∀ B ⊆ A, Collinear ℝ (B : Set ℝ²) → (#B : ℝ) * Real.log n < n) →
    (∀ B ⊆ A, (∀ y ∈ A, ∀ z ∈ A, y ≠ z →
      #(B.filter fun x => dist x y = dist x z) ≤ 2) → (#B : ℝ) * Real.log n < n) →
    (∀ x ∈ A, ((n : ℝ) - 1) * Real.sqrt (Real.log n) <
      (#(A.offDiag.filter fun p => dist x p.1 = dist x p.2) : ℝ)) →
    ∃ x ∈ A, n ^ 2 ≤ K ^ 2 * Nat.log 3 n * (distinctDistancesFrom A x) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos604_erdos_604_variants_average_R2.H3 := fun h1 h2 => h1 h2

end OMA.R_Erdos604_erdos_604_variants_average_R2_H3_R1
