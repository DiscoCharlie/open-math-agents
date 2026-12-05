import OMAReductions.R_Erdos142_erdos_142_variants_lower_R14

/-!
# Erdős Problem 142 (lower): pure-`ℕ` dyadic binary-log core in `ZMod p`

The parent subgoal asks that for every `k ≥ 4` and real `ε > 0`, every `k`-AP-free subset
`E : Finset (ZMod p)` for sufficiently large primes `p` satisfies `|E| ≤ ε * (p / Real.log p)`.

We eliminate `ℝ`, `Real.log`, division, and arbitrary `k, ε` completely:
1. Since `p < 2 ^ (Nat.log 2 p + 1)` and `Real.log 2 < 1`, we have
   `Real.log (p : ℝ) < Nat.log 2 p + 1`, so the pure-`ℕ` inequality
   `2 ^ m * (Nat.log 2 p + 1) * E.card ≤ p` implies `|E| ≤ (1 / 2 ^ m) * (p / Real.log p)`.
2. Every `k₁`-AP-free set is `k₂`-AP-free whenever `k₁ ≤ k₂`, restricting `k ≥ 4` to dyadic
   lengths `2 ^ (r + 2)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R14_H2_R1

/-- Bridge: pure-`ℕ` dyadic binary-log bounds in `ZMod p` imply the parent real `o(p / log p)` core. -/
def H1 : Prop :=
  (∀ r m : ℕ, ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
      ∀ E : Finset (ZMod p),
        (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin (2 ^ (r + 2)), a + (j.val : ZMod p) * d ∉ E) →
        2 ^ m * (Nat.log 2 p + 1) * E.card ≤ p) →
    ∀ k : ℕ, 4 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
      ∀ E : Finset (ZMod p),
        (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ E) →
        (E.card : ℝ) ≤ ε * ((p : ℝ) / Real.log (p : ℝ))

/-- Pure-`ℕ` dyadic binary-log core in prime cyclic groups `ZMod p`. -/
def H2 : Prop :=
  ∀ r m : ℕ, ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
    ∀ E : Finset (ZMod p),
      (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin (2 ^ (r + 2)), a + (j.val : ZMod p) * d ∉ E) →
      2 ^ m * (Nat.log 2 p + 1) * E.card ≤ p

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R14.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos142_erdos_142_variants_lower_R14_H2_R1
