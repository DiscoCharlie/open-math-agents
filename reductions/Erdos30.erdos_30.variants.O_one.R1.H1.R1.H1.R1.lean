import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R1_H1_R1

/-!
# Erdős Problem 30 (`O(1)` variant, `R1.H1.R1.H1`): Bertrand cutoff, composite `m ≥ 6`, & 0-indexed core

The parent subgoal asks for `d, c : ℕ` such that every squarefree `m` whose interval `[m, m + d]`
contains no prime powers admits an `m`-element Sidon subset of `Icc 1 (m ^ 2 + c * m)`.

Setting `d = max c 1`, we prove unconditionally via Bertrand's postulate:
1. `¬ m.Prime`, `m ≠ 0`, `m ≠ 1`, `m ≠ 4`, whence `6 ≤ m` (the smallest squarefree composite).
2. `c < m` (if `m ≤ c`, Bertrand's postulate yields a prime `p ∈ (m, 2 * m] ⊆ [m, m + d]`).
3. Shifting by `+ 1` transfers 0-indexed Sidon packings in `Finset.range (m ^ 2 + c * m)` to
   `Finset.Icc 1 (m ^ 2 + c * m)`.
-/

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R1_H1_R1_H1_R1

/-- Bridge: single-parameter 0-indexed Sidon packing for composite squarefree `m ≥ max 6 (c + 1)`
implies the parent `R1.H1.R1.H1`. -/
def H1 : Prop :=
  (∃ c : ℕ, ∀ m : ℕ, 6 ≤ m → c < m → Squarefree m → ¬ m.Prime →
      (∀ q : ℕ, m ≤ q → q ≤ m + max c 1 → ¬ IsPrimePow q) →
      ∃ A : Finset ℕ, A ⊆ Finset.range (m ^ 2 + c * m) ∧ IsSidon (A : Set ℕ) ∧ A.card = m) →
    ∃ d c : ℕ, ∀ m : ℕ, Squarefree m → (∀ q : ℕ, m ≤ q → q ≤ m + d → ¬ IsPrimePow q) →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (m ^ 2 + c * m) ∧ IsSidon (A : Set ℕ) ∧ A.card = m

/-- Single-parameter 0-indexed core for squarefree composite sizes `m ≥ max 6 (c + 1)`. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ m : ℕ, 6 ≤ m → c < m → Squarefree m → ¬ m.Prime →
    (∀ q : ℕ, m ≤ q → q ≤ m + max c 1 → ¬ IsPrimePow q) →
    ∃ A : Finset ℕ, A ⊆ Finset.range (m ^ 2 + c * m) ∧ IsSidon (A : Set ℕ) ∧ A.card = m

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R1_H1_R1.H1 := fun h1 h2 => h1 h2

end OMA.R_Erdos30_erdos_30_variants_O_one_R1_H1_R1_H1_R1
