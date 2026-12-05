import OMAReductions.R_Erdos687_erdos_687_parts_iii_R5_H2_R1
import Mathlib

/-!
# Simultaneous Hypothesis/Conclusion Dyadic Power-Lifting (`Erdos687.parts.iii.R5.H2.R1.H2.R1`)

We deepen `OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1.H2` (the prime-product covering core of
Erdős Problem 687 Part III) via simultaneous `k₁ ≤ k₂` power-lifting monotonicity:

1. **Bidirectional `k₁ ≤ k₂` Power-Lifting (`H1`)**: for `1 ≤ k₁ ≤ k₂` and `1 ≤ x`,
   `z ^ k₂ ≤ x ^ (k₂ + 1) → z ^ k₁ ≤ x ^ (k₁ + 1)`. Applied in the contrapositive to the
   negated small-prime-product covering hypothesis (`¬ ∃ S, (∏ p ∈ S, p)^k₁ ≤ x^(k₁+1) → ¬ ∃ S, (∏ p ∈ S, p)^k₂ ≤ x^(k₂+1)`)
   and directly to the conclusion (`y ^ k₂ ≤ x ^ (k₂ + 1) → y ^ k₁ ≤ x ^ (k₁ + 1)`), this shows
   that solving the core at `k₂ ≥ k₁` solves it at `k₁`.
2. **Dyadic-Precision Core (`H2`)**: restricts `k ≥ 2` strictly to powers of two `k = 2 ^ (m + 1)`.
-/

namespace OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H2_R1

/-- Exact `k₁ ≤ k₂` power-lifting monotonicity: `z ^ k₂ ≤ x ^ (k₂ + 1) → z ^ k₁ ≤ x ^ (k₁ + 1)`. -/
def H1 : Prop :=
  ∀ k₁ k₂ z x : ℕ, 1 ≤ k₁ → k₁ ≤ k₂ → 1 ≤ x → z ^ k₂ ≤ x ^ (k₂ + 1) → z ^ k₁ ≤ x ^ (k₁ + 1)

/-- Dyadic-precision (`k = 2 ^ (m + 1)`) prime-product covering core for Erdős Problem 687(iii). -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ X : ℕ, ∀ x : ℕ, 5 ≤ x → X ≤ x → ∀ y : ℕ, x < y →
    (∃ a : ℕ → ℕ,
      (∃ p ≤ x, p.Prime ∧ a p % p ≠ 0) ∧
      (∀ t ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ t % p = a p % p) ∧
      ¬ ∃ S : Finset ℕ, S ⊆ (Finset.range (x + 1)).filter Nat.Prime ∧
        (∏ p ∈ S, p) ^ (2 ^ (m + 1)) ≤ x ^ (2 ^ (m + 1) + 1) ∧
        ∀ t ∈ Finset.Icc 1 y, ∃ p ∈ S, t % p = a p % p) →
    y ^ (2 ^ (m + 1)) ≤ x ^ (2 ^ (m + 1) + 1)

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1.H2 := by
  intro hlift h2 k hk
  obtain ⟨X, hX⟩ := h2 k
  refine ⟨X, fun x hx5 hxX y hxy ⟨a, hnonzero, hcov, hnoS⟩ => ?_⟩
  have hk_le : k ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
  have hnoS' : ¬ ∃ S : Finset ℕ, S ⊆ (Finset.range (x + 1)).filter Nat.Prime ∧
      (∏ p ∈ S, p) ^ (2 ^ (k + 1)) ≤ x ^ (2 ^ (k + 1) + 1) ∧
      ∀ t ∈ Finset.Icc 1 y, ∃ p ∈ S, t % p = a p % p := by
    rintro ⟨S, hSsub, hSprod, hScov⟩
    exact hnoS ⟨S, hSsub, hlift k (2 ^ (k + 1)) (∏ p ∈ S, p) x (by omega) hk_le (by omega) hSprod, hScov⟩
  have hy_big := hX x hx5 hxX y hxy ⟨a, hnonzero, hcov, hnoS'⟩
  exact hlift k (2 ^ (k + 1)) y x (by omega) hk_le (by omega) hy_big

end OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H2_R1
