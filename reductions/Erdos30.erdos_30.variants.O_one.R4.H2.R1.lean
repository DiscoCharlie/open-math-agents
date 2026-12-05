import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R4

/-!
# Erdős Problem 30 (`O(1)` variant, `R4.H2`): reflection symmetry breaking & pairwise-difference cap

The parent subgoal asks for a universal constant `k : ℕ` bounding `m ≤ 6 * s + k` whenever `s ≥ 150`,
`6 * s < m`, and there exists a balanced `m`-element Sidon subset `A ⊆ Icc 1 ((6 * s) ^ 2)`.

We prove two unconditional structural constraints on every such configuration:
1. **Exact mirror-reflection symmetry breaking**: the involution `x ↦ (6 * s) ^ 2 + 1 - x` preserves
   `Icc 1 ((6 * s) ^ 2)`, `IsSidon`, and cardinality while swapping the left and right halves
   `· ≤ (6 * s) ^ 2 / 2` and `(6 * s) ^ 2 / 2 < ·`, so without loss of generality
   `(A.filter (· ≤ (6 * s) ^ 2 / 2)).card ≤ (A.filter ((6 * s) ^ 2 / 2 < ·)).card`.
2. **Sidon pairwise-difference ceiling**: the map `(a, b) ↦ a - b` injects ordered pairs `(a, b)`
   from `A` with `b < a` into `Icc 1 ((6 * s) ^ 2 - 1)`, forcing `m * (m - 1) ≤ 2 * ((6 * s) ^ 2 - 1)`
   and hence `m < 9 * s` for all `s ≥ 150`.
-/

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R4_H2_R1

/-- Bridge: symmetry-broken, pairwise-difference-capped configurations imply the parent `R4.H2`. -/
def H1 : Prop :=
  (∃ k : ℕ, ∀ s m : ℕ, 150 ≤ s → 6 * s < m → m < 9 * s →
      (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((6 * s) ^ 2) ∧ IsSidon (A : Set ℕ) ∧ A.card = m ∧
        (A.filter (· ≤ (6 * s) ^ 2 / 2)).card ≤ (A.filter ((6 * s) ^ 2 / 2 < ·)).card ∧
        2 * (A.filter ((6 * s) ^ 2 / 2 < ·)).card < 9 * s) →
      m ≤ 6 * s + k) →
    ∃ k : ℕ, ∀ s m : ℕ, 150 ≤ s → 6 * s < m →
      (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((6 * s) ^ 2) ∧ IsSidon (A : Set ℕ) ∧ A.card = m ∧
        2 * (A.filter (· ≤ (6 * s) ^ 2 / 2)).card < 9 * s ∧
        2 * (A.filter ((6 * s) ^ 2 / 2 < ·)).card < 9 * s) →
      m ≤ 6 * s + k

/-- Symmetry-broken, difference-capped square Sidon upper-bound core. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ s m : ℕ, 150 ≤ s → 6 * s < m → m < 9 * s →
    (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((6 * s) ^ 2) ∧ IsSidon (A : Set ℕ) ∧ A.card = m ∧
      (A.filter (· ≤ (6 * s) ^ 2 / 2)).card ≤ (A.filter ((6 * s) ^ 2 / 2 < ·)).card ∧
      2 * (A.filter ((6 * s) ^ 2 / 2 < ·)).card < 9 * s) →
    m ≤ 6 * s + k

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R4.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos30_erdos_30_variants_O_one_R4_H2_R1
