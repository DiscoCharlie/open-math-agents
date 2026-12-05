import OMAReductions.R_Erdos138_erdos_138_variants_quotient_R1

/-!
# Erdős Problem 138 (quotient, `R1.H2`): dyadic blowup factor & `k ≥ 2` core

The parent subgoal asks that for every blowup factor `M : ℕ`, for all sufficiently large `k`,
a `k`-AP-free 2-coloring of `[1, W(k) - 1]` implies a `(k + 1)`-AP-free 2-coloring of `[1, M * W(k)]`.

Using `coloring_restrict_avoid` (interval-prefix restriction), if `[1, M₂ * W(k)]` admits a
`(k + 1)`-AP-free 2-coloring and `M₁ ≤ M₂`, then `[1, M₁ * W(k)]` does as well. We therefore
reduce arbitrary `M : ℕ` to dyadic blowup factors `2 ^ (m + 1)` and enforce `2 ≤ k`.
-/

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R1_H2_R1

/-- Bridge: dyadic blowup factors `2 ^ (m + 1)` for `k ≥ 2` imply the parent `R1.H2`. -/
def H1 : Prop :=
  (∀ m : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 2 ≤ k →
      (∃ c : Finset.Icc 1 (Erdos138.W k - 1) → Fin 2, ¬ ContainsMonoAPofLength c k) →
      ∃ c' : Finset.Icc 1 (2 ^ (m + 1) * Erdos138.W k) → Fin 2,
        ¬ ContainsMonoAPofLength c' (k + 1)) →
    ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (∃ c : Finset.Icc 1 (Erdos138.W k - 1) → Fin 2, ¬ ContainsMonoAPofLength c k) →
      ∃ c' : Finset.Icc 1 (M * Erdos138.W k) → Fin 2, ¬ ContainsMonoAPofLength c' (k + 1)

/-- Dyadic blowup core: `2 ^ (m + 1) * W(k)` with `2 ≤ k`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 2 ≤ k →
    (∃ c : Finset.Icc 1 (Erdos138.W k - 1) → Fin 2, ¬ ContainsMonoAPofLength c k) →
    ∃ c' : Finset.Icc 1 (2 ^ (m + 1) * Erdos138.W k) → Fin 2,
      ¬ ContainsMonoAPofLength c' (k + 1)

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_quotient_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos138_erdos_138_variants_quotient_R1_H2_R1
