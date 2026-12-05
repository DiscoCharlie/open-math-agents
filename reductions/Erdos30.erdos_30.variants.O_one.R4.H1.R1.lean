import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R4

/-!
# Erdős Problem 30 (`O(1)` variant, `R4.H1`): Bertrand large-`k` cutoff & 0-indexed single-parameter core

The parent subgoal asks for `d, c : ℕ` such that every `k ≥ 1` whose interval `[6 * k, 6 * k + d]`
contains no prime powers admits a `6 * k`-element Sidon subset of `Icc 1 ((6 * k)^2 + c * (6 * k))`.

We establish two unconditional simplifications:
1. **Bertrand prime-power desert cutoff**: by Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`),
   every `k ≥ 1` has a prime `p ∈ (6 * k, 12 * k]`. Hence whenever `6 * k ≤ d`, `[6 * k, 6 * k + d]`
   necessarily contains a prime power, so any prime-power desert automatically satisfies `d < 6 * k`.
2. **Single-parameter & 0-indexed normalization**: setting `d = 6 * c` forces `c < k` automatically,
   and translation `x ↦ x + 1` transfers 0-indexed Sidon packings in `Finset.range ((6 * k)^2 + c * (6 * k))`
   to `Icc 1 ((6 * k)^2 + c * (6 * k))`.
-/

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R4_H1_R1

/-- Bridge: single-parameter 0-indexed Sidon packing for `k > c` implies the parent `R4.H1`. -/
def H1 : Prop :=
  (∃ c : ℕ, ∀ k : ℕ, c < k →
      (∀ q : ℕ, 6 * k ≤ q → q ≤ 6 * k + 6 * c → ¬ IsPrimePow q) →
      ∃ A : Finset ℕ, A ⊆ Finset.range ((6 * k) ^ 2 + c * (6 * k)) ∧
        IsSidon (A : Set ℕ) ∧ A.card = 6 * k) →
    ∃ d c : ℕ, ∀ k : ℕ, 1 ≤ k →
      (∀ q : ℕ, 6 * k ≤ q → q ≤ 6 * k + d → ¬ IsPrimePow q) →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((6 * k) ^ 2 + c * (6 * k)) ∧
        IsSidon (A : Set ℕ) ∧ A.card = 6 * k

/-- Single-parameter 0-indexed core with automatic Bertrand cutoff `c < k`. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ k : ℕ, c < k →
    (∀ q : ℕ, 6 * k ≤ q → q ≤ 6 * k + 6 * c → ¬ IsPrimePow q) →
    ∃ A : Finset ℕ, A ⊆ Finset.range ((6 * k) ^ 2 + c * (6 * k)) ∧
      IsSidon (A : Set ℕ) ∧ A.card = 6 * k

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R4.H1 := fun h1 h2 => h1 h2

end OMA.R_Erdos30_erdos_30_variants_O_one_R4_H1_R1
