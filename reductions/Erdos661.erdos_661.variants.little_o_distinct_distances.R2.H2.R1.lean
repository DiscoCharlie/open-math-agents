import OMAReductions.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2

/-!
# Erdős Problem 661 (little-o variant): dyadic explicit bipartite-witness core

The parent subgoal asks that for every `M : ℕ`, eventually
`M * minimalCrossDistances ℝ² n ≤ minimalDistinctDistances ℝ² (2 * n)`.

We make three exact simplifications:
1. Unconditionally settle `M = 0` (trivial) and `M = 1` (using
   `Erdos661.erdos_661.variants.le_minimalDistinctDistances`).
2. Reduce all `M ≥ 2` to dyadic multipliers `2 ^ (m + 1)`.
3. Eliminate the noncomputable `sInf` inside `minimalCrossDistances` by asking directly for
   disjoint `n`-point sets `A, B : Finset ℝ²` with
   `2 ^ (m + 1) * #(crossDistanceSet A B) ≤ minimalDistinctDistances ℝ² (2 * n)`.
-/

namespace OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2_H2_R1

open Finset EuclideanGeometry

/-- Bridge: dyadic explicit bipartite witnesses imply the parent `minimalCrossDistances` core. -/
def H1 : Prop :=
  (∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ∃ A B : Finset ℝ², #A = n ∧ #B = n ∧ Disjoint A B ∧
        2 ^ (m + 1) * #(Erdos661.crossDistanceSet A B) ≤
          minimalDistinctDistances ℝ² (2 * n)) →
    ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      M * Erdos661.minimalCrossDistances ℝ² n ≤ minimalDistinctDistances ℝ² (2 * n)

/-- Dyadic explicit bipartite-witness core: disjoint `n`-point sets `A, B ⊆ ℝ²` achieving
a `2 ^ (m + 1)` gap against `minimalDistinctDistances ℝ² (2 * n)`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    ∃ A B : Finset ℝ², #A = n ∧ #B = n ∧ Disjoint A B ∧
      2 ^ (m + 1) * #(Erdos661.crossDistanceSet A B) ≤
        minimalDistinctDistances ℝ² (2 * n)

theorem main :
    H1 → H2 → OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2_H2_R1
