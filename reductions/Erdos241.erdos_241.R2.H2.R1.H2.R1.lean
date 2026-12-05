import OMAReductions.R_Erdos241_erdos_241_R2_H2_R1
import Mathlib

/-!
# Dyadic-Precision Monotonicity Reduction for Bose–Chowla `B₃` Upper Bound (`Erdos241.R2.H2.R1.H2.R1`)

We deepen `OMA.R_Erdos241_erdos_241_R2_H2_R1.H2` (the integer upper bound core
`∀ k ≥ 1, ∃ M, ∀ N ≥ M, (k + 1) ^ 3 * f N 3 ^ 3 ≤ (k + 2) ^ 3 * N` of `$100` Erdős Problem 241)
by proving exact `k₁ ≤ k₂` monotonicity of the cube-ratio inequality and restricting the precision
parameter strictly to powers of two `k = 2 ^ m`:

1. **Exact `k₁ ≤ k₂` Cube-Ratio Monotonicity (`H1`)**: for all `k₁ ≤ k₂` and `a, N : ℕ`,
   `(k₂ + 1) ^ 3 * a ^ 3 ≤ (k₂ + 2) ^ 3 * N` implies `(k₁ + 1) ^ 3 * a ^ 3 ≤ (k₁ + 2) ^ 3 * N`
   (since `(k₂ + 2) / (k₂ + 1) ≤ (k₁ + 2) / (k₁ + 1)`).
2. **Dyadic-Precision `B₃` Upper-Bound Core (`H2`)**: restricts `k` strictly to `2 ^ m` (`m : ℕ`).
-/

namespace OMA.R_Erdos241_erdos_241_R2_H2_R1_H2_R1

/-- Exact `k₁ ≤ k₂` monotonicity of `(k + 1) ^ 3 * a ^ 3 ≤ (k + 2) ^ 3 * N`. -/
def H1 : Prop :=
  ∀ k₁ k₂ a N : ℕ, k₁ ≤ k₂ →
    (k₂ + 1) ^ 3 * a ^ 3 ≤ (k₂ + 2) ^ 3 * N →
    (k₁ + 1) ^ 3 * a ^ 3 ≤ (k₁ + 2) ^ 3 * N

/-- Dyadic-precision (`k = 2 ^ m`) upper-bound core for `Erdos241.f N 3`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    (2 ^ m + 1) ^ 3 * Erdos241.f N 3 ^ 3 ≤ (2 ^ m + 2) ^ 3 * N

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_R2_H2_R1.H2 := by
  intro hmono h2 k _hk
  obtain ⟨M, hM⟩ := h2 k
  exact ⟨M, fun N hN => hmono k (2 ^ k) (Erdos241.f N 3) N Nat.lt_two_pow_self.le (hM N hN)⟩

end OMA.R_Erdos241_erdos_241_R2_H2_R1_H2_R1
