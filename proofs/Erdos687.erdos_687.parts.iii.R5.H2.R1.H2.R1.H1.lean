import OMAReductions.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H2_R1

/-!
Proof of `Erdos687.erdos_687.parts.iii.R5.H2.R1.H2.R1.H1`.

Raising `z ^ k₁` to power `k₂` gives `(z ^ k₂) ^ k₁ ≤ (x ^ (k₂ + 1)) ^ k₁ = x ^ (k₁ * k₂ + k₁)
≤ x ^ (k₁ * k₂ + k₂) = (x ^ (k₁ + 1)) ^ k₂` (using `1 ≤ x` and `k₁ ≤ k₂`), and cancelling the
`k₂`-th power via `Nat.pow_le_pow_iff_left` (`k₂ ≠ 0`) yields `z ^ k₁ ≤ x ^ (k₁ + 1)`.
-/

namespace OMA.P_Erdos687_erdos_687_parts_iii_R5_H2_R1_H2_R1_H1

end OMA.P_Erdos687_erdos_687_parts_iii_R5_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H2_R1.H1 := by
  intro k₁ k₂ z x hk₁ hk hx hz
  have hk₂ : k₂ ≠ 0 := by omega
  rw [← Nat.pow_le_pow_iff_left hk₂]
  have hlhs : (z ^ k₁) ^ k₂ = (z ^ k₂) ^ k₁ := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hmid : (x ^ (k₂ + 1)) ^ k₁ = x ^ (k₁ * k₂ + k₁) := by
    rw [← pow_mul]
    congr 1; ring
  have hrhs : (x ^ (k₁ + 1)) ^ k₂ = x ^ (k₁ * k₂ + k₂) := by
    rw [← pow_mul]
    congr 1; ring
  rw [hlhs, hrhs]
  calc (z ^ k₂) ^ k₁
      ≤ (x ^ (k₂ + 1)) ^ k₁ := Nat.pow_le_pow_left hz k₁
    _ = x ^ (k₁ * k₂ + k₁) := hmid
    _ ≤ x ^ (k₁ * k₂ + k₂) := Nat.pow_le_pow_right hx (by omega)
