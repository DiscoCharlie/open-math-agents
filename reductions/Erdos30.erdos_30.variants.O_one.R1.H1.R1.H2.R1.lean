import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R1_H1_R1

/-!
# Erdős Problem 30 (`O(1)` variant, `R1.H1.R1.H2`): Bertrand cutoff, `12 ≤ m`, & 0-indexed core

The parent subgoal asks for `d, c : ℕ` such that every non-squarefree `m` whose interval
`[m, m + d]` contains no prime powers admits an `m`-element Sidon subset of `Icc 1 (m ^ 2 + c * m)`.

Setting `d = max c 2`, we prove unconditionally via Bertrand's postulate:
1. `12 ≤ m` (the smallest non-squarefree non-prime-power positive integer: `0` has `2 ∈ [0, 2]`,
   `1, 2, 3, 5, 6, 7, 10, 11` are squarefree, and `4, 8, 9` are prime powers).
2. `c < m` (by Bertrand's postulate, since `m ≤ c` puts a prime `p ∈ (m, 2 * m] ⊆ [m, m + d]`).
3. `¬ IsPrimePow m`, and `+ 1` shifts 0-indexed Sidon packings in `Finset.range (m ^ 2 + c * m)`
   to `Finset.Icc 1 (m ^ 2 + c * m)`.
-/

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R1_H1_R1_H2_R1

/-- Bridge: single-parameter 0-indexed Sidon packing for non-squarefree `m ≥ max 12 (c + 1)`
implies the parent `R1.H1.R1.H2`. -/
def H1 : Prop :=
  (∃ c : ℕ, ∀ m : ℕ, 12 ≤ m → c < m → ¬ Squarefree m → ¬ IsPrimePow m →
      (∀ q : ℕ, m ≤ q → q ≤ m + max c 2 → ¬ IsPrimePow q) →
      ∃ A : Finset ℕ, A ⊆ Finset.range (m ^ 2 + c * m) ∧ IsSidon (A : Set ℕ) ∧ A.card = m) →
    ∃ d c : ℕ, ∀ m : ℕ, ¬ Squarefree m → (∀ q : ℕ, m ≤ q → q ≤ m + d → ¬ IsPrimePow q) →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (m ^ 2 + c * m) ∧ IsSidon (A : Set ℕ) ∧ A.card = m

/-- Single-parameter 0-indexed core for non-squarefree non-prime-power `m ≥ max 12 (c + 1)`. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ m : ℕ, 12 ≤ m → c < m → ¬ Squarefree m → ¬ IsPrimePow m →
    (∀ q : ℕ, m ≤ q → q ≤ m + max c 2 → ¬ IsPrimePow q) →
    ∃ A : Finset ℕ, A ⊆ Finset.range (m ^ 2 + c * m) ∧ IsSidon (A : Set ℕ) ∧ A.card = m

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R1_H1_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos30_erdos_30_variants_O_one_R1_H1_R1_H2_R1
