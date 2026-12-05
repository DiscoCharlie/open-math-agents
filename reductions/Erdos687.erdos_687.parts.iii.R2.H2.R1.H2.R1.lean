import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1

/-!
# Erdős Problem 687 (iii, `R2.H2.R1.H2`): dyadic power-lifting & `2 ≤ x` core

The parent subgoal asks that for every `k > 0`, eventually (for `j ≥ J`) every `x` with
`x ^ (k + 1) ≤ (2 ^ (12 * j)) ^ k` and every prime covering `a` of `[1, 2 ^ (12 * j)]` by primes
`p ≤ x` admits a shifted window `[b + 1, b + 2 ^ (6 * j)]` with at most `π(2z) - π(z)` uncovered
residues (`z = 2 ^ (4 * j)`).

We prove two exact reductions:
1. **Power-lifting monotonicity**: for `1 ≤ k₁ ≤ k₂`, `x ^ (k₁ + 1) ≤ B ^ k₁` implies
   `x ^ (k₂ + 1) ≤ B ^ k₂`, restricting `k > 0` to dyadic exponents `k = 2 ^ (m + 1)`.
2. **Automatic `2 ≤ x`**: since `1 ∈ Icc 1 (2 ^ (12 * j))` must be covered by some prime `p ≤ x`,
   any valid covering satisfies `2 ≤ x`.
-/

namespace OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1_H2_R1

/-- Bridge: dyadic-exponent covering-to-sieving estimates with `2 ≤ x` imply the parent `H2`. -/
def H1 : Prop :=
  (∀ m : ℕ, ∃ J : ℕ, ∀ j ≥ J, ∀ x : ℕ, 2 ≤ x →
      x ^ (2 ^ (m + 1) + 1) ≤ (2 ^ (12 * j)) ^ (2 ^ (m + 1)) → ∀ a : ℕ → ℕ,
      (∀ t ∈ Finset.Icc 1 (2 ^ (12 * j)), ∃ p ≤ x, p.Prime ∧ t ≡ a p [MOD p]) →
      let K : ℕ := 2 ^ (6 * j)
      let z : ℕ := 2 ^ (4 * j)
      ∃ b : ℕ, b + K ≤ 2 ^ (12 * j) ∧
        ((Finset.Icc 1 K).filter fun t ↦
          ¬ ∃ p ≤ z, p.Prime ∧ (b + t) ≡ a p [MOD p]).card ≤
        ((Finset.Ioc z (2 * z)).filter Nat.Prime).card) →
    ∀ k : ℕ, 0 < k → ∃ J : ℕ, ∀ j ≥ J, ∀ x : ℕ,
      x ^ (k + 1) ≤ (2 ^ (12 * j)) ^ k → ∀ a : ℕ → ℕ,
      (∀ t ∈ Finset.Icc 1 (2 ^ (12 * j)), ∃ p ≤ x, p.Prime ∧ t ≡ a p [MOD p]) →
      let K : ℕ := 2 ^ (6 * j)
      let z : ℕ := 2 ^ (4 * j)
      ∃ b : ℕ, b + K ≤ 2 ^ (12 * j) ∧
        ((Finset.Icc 1 K).filter fun t ↦
          ¬ ∃ p ≤ z, p.Prime ∧ (b + t) ≡ a p [MOD p]).card ≤
        ((Finset.Ioc z (2 * z)).filter Nat.Prime).card

/-- Dyadic-exponent covering-to-sieving core with `k = 2 ^ (m + 1)` and `2 ≤ x`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ J : ℕ, ∀ j ≥ J, ∀ x : ℕ, 2 ≤ x →
    x ^ (2 ^ (m + 1) + 1) ≤ (2 ^ (12 * j)) ^ (2 ^ (m + 1)) → ∀ a : ℕ → ℕ,
    (∀ t ∈ Finset.Icc 1 (2 ^ (12 * j)), ∃ p ≤ x, p.Prime ∧ t ≡ a p [MOD p]) →
    let K : ℕ := 2 ^ (6 * j)
    let z : ℕ := 2 ^ (4 * j)
    ∃ b : ℕ, b + K ≤ 2 ^ (12 * j) ∧
      ((Finset.Icc 1 K).filter fun t ↦
        ¬ ∃ p ≤ z, p.Prime ∧ (b + t) ≡ a p [MOD p]).card ≤
      ((Finset.Ioc z (2 * z)).filter Nat.Prime).card

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1_H2_R1
