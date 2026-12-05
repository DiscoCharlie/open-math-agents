import OMAReductions.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1

namespace OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∃ r N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
    n ^ 2 ≤ 2 ^ r * Nat.log 2 n * (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) (2 * n)) ^ 2) →
  ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n →
    n ^ 2 ≤ C * Nat.log 2 n * (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) (2 * n)) ^ 2

def H2 : Prop :=
  ∃ r N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
    n ^ 2 ≤ 2 ^ r * Nat.log 2 n * (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) (2 * n)) ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1_H2_R1
